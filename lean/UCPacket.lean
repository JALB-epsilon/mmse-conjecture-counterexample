import UALogistic
import UECancel

/-! # Uniform bounds for a central perturbation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Pattern

variable (p : Pattern k d)

/-- Eventual hypotheses for a single central perturbation. -/
structure RegularAt (C N : ℝ) : Prop where
  level : 16 ≤ C
  large : 8*C ≤ N
  small : 8*C*Real.exp (-N/8) ≤ 1
  base : p.base.Controlled C
  left : (p.left N).Controlled (N+C)
  right : (p.right N).Controlled C
  inserted : p.left N = p.base.addOrigin (p.tiny_pos N)
  ordinary : (p.right N).S = p.base.S
  left_weights : ∀ u, (p.left N).w u = p.base.w u + if u = 0 then tiny p.base N else 0
  right_weights : ∀ u, (p.right N).w u = p.base.w u + tiny p.base N * p.v u
  matched : (p.left N).Matched (p.right N) 0 d k
  spaceL : (p.left N).Spaced 1
  spaceR : (p.right N).Spaced 1
  diff : (p.left N).variation (p.right N) ≤ C * Real.exp (-N)
  ord : (p.right N).variation p.base ≤ C * Real.exp (-N)

lemma regularAt_eventually : ∃ C : ℝ, 16 ≤ C ∧ ∀ᶠ N : ℝ in atTop, p.RegularAt C N := by
  obtain ⟨C, hC, hP, hf⟩ := p.regular
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, p.change, p.left_eq_addOrigin, smallness_eventually C,
    eventually_ge_atTop (8*C)] with N h he hi hs hn
  obtain ⟨hl, hr, hsl, hsr, hv, hv'⟩ := h
  obtain ⟨_, hS, hwl, hwr, _, _, hmatch⟩ := he
  exact ⟨hC, hn, hs, hP, hl, hr, hi, hS, hwl, hwr, hmatch, hsl, hsr, hv, hv'⟩

def ordinaryGain (N : ℝ) (s : ℂ) := p.base.B s - (p.right N).B s

def normalized (N t : ℝ) := p.complexDiff N t / ((tiny p.base N * t : ℝ) : ℂ)

def sizeBound (C : ℝ) := 2 * (d+d)^2 * C / (2*p.base.w 1)

def localBound (C : ℝ) := Cloud.cancellationCost * 2^4 * C * d^k / (2*p.base.w 1)

def highBound := 4 * (10:ℝ)^10 * 2^4 / (2*p.base.w 1)

lemma sizeBound_nonneg (hC : 0 < C) : 0 ≤ p.sizeBound C := by
  have hw := p.base.pos 1 p.pos
  unfold sizeBound
  positivity

lemma localBound_nonneg (hC : 0 < C) : 0 ≤ p.localBound C := by
  have hw := p.base.pos 1 p.pos
  have hd : 0 < d := by linarith [p.radius]
  have hc := Cloud.cancellationCost_pos
  unfold localBound
  positivity

lemma highBound_nonneg : 0 ≤ p.highBound := by
  have hw := p.base.pos 1 p.pos
  unfold highBound
  positivity

variable {p}

namespace RegularAt

lemma C_pos (h : p.RegularAt C N) : 0 < C := by linarith [h.level]
lemma N_pos (h : p.RegularAt C N) : 0 < N := by linarith [h.level, h.large]
lemma N_ge (h : p.RegularAt C N) : 1 ≤ N := by linarith [h.level, h.large]

lemma right_large (h : p.RegularAt C N) : (p.right N).Controlled (N+C) := by
  refine ⟨h.right.total_le, fun u hu => ?_⟩
  exact (Real.exp_le_exp.mpr (by linarith [h.N_pos] : -(N+C) ≤ -C)).trans
    (h.right.floor u hu)

lemma left_bound (h : p.RegularAt C N) : ∀ u ∈ (p.left N).S, |u| ≤ d := by
  simpa only [sub_zero] using h.matched.left

lemma right_bound (h : p.RegularAt C N) : ∀ u ∈ (p.right N).S, |u| ≤ d := by
  simpa only [sub_zero] using h.matched.right

lemma left_sites (h : p.RegularAt C N) : (p.left N).S = insert 0 p.base.S := by
  rw [h.inserted]
  rfl

lemma split (h : p.RegularAt C N) (s : ℂ) :
    p.complexDiff N s = p.insertGain N s + p.ordinaryGain N s := by
  rw [complexDiff, h.inserted, insertGain, ordinaryGain]
  ring

lemma full_guard (h : p.RegularAt C N) (hs : Sector C s) (ht : s.re < 7*N/4) :
    (p.left N).Guarded (4*C+1) s := by
  rw [h.inserted]
  exact (p.block_eventually h.base h.small hs ht).self_of_nhds.full

lemma analytic (h : p.RegularAt C N) (hs : Sector C s) (ht : s.re < 7*N/4) :
    AnalyticAt ℂ (p.complexDiff N) s := by
  rw [show p.complexDiff N = fun z => p.insertGain N z + p.ordinaryGain N z from funext h.split]
  exact (p.insertGain_analytic h.base h.small hs ht).add
    ((h.base.B_analytic hs).sub (h.right.B_analytic hs))

lemma size (h : p.RegularAt C N) (ht : 0 < t) :
    ‖p.normalized N t‖ ≤ p.sizeBound C := by
  have hd : 0 ≤ d := by linarith [p.radius]
  have hw := p.base.pos 1 p.pos
  have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  have hu := ((p.left N).guarded_real t).B_variation ((p.right N).guarded_real t) ht
    (by rw [hnorm, Complex.ofReal_re]; linarith) hd h.left_bound h.right_bound
  rw [hnorm, one_mul] at hu
  rw [normalized, norm_div, Complex.norm_real, Real.norm_of_nonneg
    (mul_pos (p.tiny_pos N) ht).le, div_le_iff₀ (mul_pos (p.tiny_pos N) ht)]
  refine hu.trans ((mul_le_mul_of_nonneg_left h.diff (by positivity)).trans_eq ?_)
  rw [sizeBound, tiny]
  field_simp

lemma ordinary_bound (h : p.RegularAt C N) (ht : 0 < t) :
    ‖p.ordinaryGain N t‖ ≤ 10^10 * C^4 * (C * Real.exp (-N)) := by
  rw [ordinaryGain, norm_sub_rev]
  exact (h.right.B_diff h.base (Sector.ofReal h.level ht) h.ordinary).trans
    (mul_le_mul_of_nonneg_left h.ord (by positivity))


lemma small_raw (h : p.RegularAt C N) (hp : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re)
    (hL : (p.left N).Guarded (2*(N+C)) s) (hR : (p.right N).Guarded (2*(N+C)) s)
    (hd : √‖s‖ * d ≤ 1) :
    ‖p.complexDiff N s‖ ≤ Cloud.cancellationCost * (2*N)^4 * (√‖s‖ * d)^k *
      (C * Real.exp (-N)) := by
  have hc := h.C_pos
  have ha := Cloud.cancellationCost_pos
  have hd' : 0 < d := by linarith [p.radius]
  refine (hL.cancellation_single hR (by linarith [h.level, h.large]) hp hn
    h.left h.right_large h.matched hd).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [h.N_pos]) (by linarith [h.large]) 4) ha.le)
      (by positivity)) h.diff (Cloud.variation_nonneg _ _) (by positivity)

lemma small_scaled (h : p.RegularAt C N) (hk : 2 ≤ k) (ht : 0 < t) (hd : √t*d ≤ 1) :
    ‖p.normalized N t‖ ≤ p.localBound C * N^4 * (√t)^(k-2) := by
  have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  have hs := Sector.ofReal (show 16 ≤ N+C by linarith [h.N_pos, h.level]) ht
  have hu := h.small_raw hs.pos hs.norm_le (h.left.guarded hs)
    (h.right_large.guarded hs) (hnorm.symm ▸ hd)
  have hw := p.base.pos 1 p.pos
  rw [normalized, norm_div, Complex.norm_real, Real.norm_of_nonneg
    (mul_pos (p.tiny_pos N) ht).le, div_le_iff₀ (mul_pos (p.tiny_pos N) ht)]
  refine hu.trans_eq ?_
  rw [hnorm, mul_pow (√t) d, show (√t)^k = (√t)^(k-2)*t by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_add, Real.sq_sqrt ht.le], localBound, tiny]
  field_simp

lemma high_raw (h : p.RegularAt C N) (ht : 0 < t) :
    ‖p.complexDiff N t‖ ≤ 4 * (10:ℝ)^10 * (2*N)^4 * Real.exp (-t/128) := by
  have hn := h.N_pos
  have hc := h.C_pos
  have hs := Sector.ofReal (show 16 ≤ N+C by linarith [h.N_pos, h.level]) ht
  have hu (P : Cloud) (hp : P.Controlled (N+C)) (hsp : P.Spaced 1) :
      ‖P.B t‖ ≤ 10^10 * (2*N)^4 * Real.exp (-t/128) * 2 := by
    have h₁ := hp.B_spacing hs zero_le_one hsp
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le, one_pow, mul_one] at h₁
    exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [h.large]) 4)
        (by positivity)) (by positivity)) hp.total_le P.total_pos.le (by positivity))
  exact (norm_sub_le ((p.left N).B t) ((p.right N).B t)).trans
    ((add_le_add (hu _ h.left h.spaceL) (hu _ h.right_large h.spaceR)).trans_eq (by ring))

lemma high_scaled (h : p.RegularAt C N) (ht : 0 < t) :
    ‖p.normalized N t‖ ≤ p.highBound * N^4 * Real.exp (N-t/128) / t := by
  have hw := p.base.pos 1 p.pos
  rw [normalized, norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos (p.tiny_pos N) ht).le,
    div_le_iff₀ (mul_pos (p.tiny_pos N) ht)]
  refine (h.high_raw ht).trans_eq ?_
  rw [highBound, tiny, Real.exp_sub, Real.exp_neg, neg_div, Real.exp_neg]
  field_simp

end RegularAt

end Pattern

end Inverse

end MMSE
