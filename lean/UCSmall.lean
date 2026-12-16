import UCLogistic

/-! # Cancellation of the normalized first variation at small signal levels -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Pattern

variable (p : Pattern k d)

/-- The fixed signed increment per unit of added central mass. -/
def increment (u : ℝ) := (if u = 0 then 1 else 0 : ℝ) - p.v u

def incrementMass := ∑ u ∈ insert 0 p.base.S, |p.increment u|

def errorCost (d C : ℝ) := (2*d)^2*(1 + C*Real.exp C)

def scaledRisk (N t y : ℝ) :=
  ((p.left N).R t y - (p.right N).R t y) / (tiny p.base N : ℂ)

private def fixedPart (t y : ℝ) :=
  ∑ u ∈ insert 0 p.base.S, (p.increment u : ℂ) *
    (ek t y u * ((u : ℂ)-p.base.m t y) * ((u : ℂ)-p.base.m t y))

private def envelope (t y : ℝ) :=
  ∑ u ∈ insert 0 p.base.S, |p.increment u| * gk t y u

lemma errorCost_nonneg (d : ℝ) (hC : 0 < C) : 0 ≤ errorCost d C := by
  unfold errorCost
  positivity

lemma incrementMass_nonneg : 0 ≤ p.incrementMass :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma envelope_nonneg (t y : ℝ) : 0 ≤ p.envelope t y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (gk_pos _ _ _).le

private lemma envelope_int (ht : 0 < t) : Integrable (p.envelope t) :=
  integrable_finset_sum _ fun u _ => (gk_integrable ht u).const_mul _

private lemma envelope_integral (ht : 0 < t) :
    (∫ y : ℝ, p.envelope t y) = p.incrementMass * (√(2*π)/√t) := by
  unfold envelope
  rw [integral_finset_sum _ (fun u _ => (gk_integrable ht u).const_mul _)]
  simp_rw [integral_const_mul, gk_integral ht, incrementMass, Finset.sum_mul]

lemma norm_D_real (P : Cloud) (t y : ℝ) : ‖P.D t y‖ = P.Dpos t y := by
  rw [Cloud.D_real, Complex.norm_real, Real.norm_of_nonneg (P.Dpos_pos _ _).le]

lemma scaledRisk_integrable (N : ℝ) (ht : 0 < t) : Integrable (p.scaledRisk N t) :=
  ((((p.left N).guarded_real t).R_integrable ht).sub
    (((p.right N).guarded_real t).R_integrable ht)).div_const _

lemma normalized_integral (N : ℝ) (ht : 0 < t) :
    p.normalized N t = ((√t / √(2*π) : ℝ) : ℂ) * ∫ y : ℝ, p.scaledRisk N t y := by
  rw [normalized, complexDiff, Cloud.B, Cloud.B, ← mul_sub,
    ← integral_sub (((p.left N).guarded_real t).R_integrable ht)
      (((p.right N).guarded_real t).R_integrable ht), prefactor_real ht]
  unfold scaledRisk
  erw [integral_div]
  push_cast
  have hq := Complex.ofReal_ne_zero.mpr (p.tiny_pos N).ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  rfl

private lemma base_bound (t y : ℝ) : ‖p.base.m t y‖ ≤ d := by
  simpa using (p.base.guarded_real t).m_support (show 0 ≤ d by linarith [p.radius]) p.bound y

variable {p}

namespace RegularAt

private lemma inserted_mean (h : p.RegularAt C N) (ht : 0 < t)
    (hTN : t ≤ N) (y : ℝ) :
    ‖(p.left N).m t y - p.base.m t y‖ ≤ 2*d * Real.exp (-N/2) := by
  have hd : 0 < d := by linarith [p.radius]
  have hl := ((p.left N).guarded_real t).D_ne y
  have hb := (p.base.guarded_real t).D_ne y
  have he : ((p.left N).m t y - p.base.m t y) * (p.left N).D t y =
      -(p.base.m t y * (tiny p.base N * ek t y 0)) := by
    rw [sub_mul, Cloud.m, div_mul_cancel₀ _ hl, h.inserted, Cloud.N_addOrigin p.no_origin,
      Cloud.D_addOrigin p.no_origin, mul_add, Cloud.m, div_mul_cancel₀ _ hb]
    ring
  have hsub : p.base.Dpos t y ≤ (p.left N).Dpos t y := by
    rw [h.inserted, Cloud.Dpos_addOrigin p.no_origin]
    exact le_add_of_nonneg_left (mul_nonneg (p.tiny_pos N).le (gk_pos _ _ _).le)
  have hs : tiny p.base N * gk t y 0 ≤ 2 * Real.exp (-N/2) * (p.left N).Dpos t y :=
    (p.tiny_vs_base N ht.le y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
      hsub (p.base.Dpos_pos _ _).le (by positivity))
  rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hl), ← norm_mul, he, norm_neg, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.tiny_pos _).le, ek_norm,
    Complex.ofReal_re, norm_D_real]
  exact (mul_le_mul (p.base_bound t y) hs
    (mul_nonneg (p.tiny_pos _).le (gk_pos _ _ _).le) hd.le).trans_eq (by ring)

private lemma weight_bound (h : p.RegularAt C N) (hu : u ∈ (p.right N).S) :
    |(p.right N).w u - p.base.w u| ≤ C * Real.exp C * Real.exp (-N/2) * (p.right N).w u := by
  have hc := h.C_pos
  have hw := h.right.floor u hu
  have hw' : 1 ≤ Real.exp C * (p.right N).w u := by
    have hh := mul_le_mul_of_nonneg_left hw (Real.exp_pos C).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  calc
    _ ≤ (p.right N).variation p.base :=
      Finset.single_le_sum (f := fun x => |(p.right N).w x - p.base.w x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_union_left _ hu)
    _ ≤ C * Real.exp (-N) := h.ord
    _ ≤ C * Real.exp (-N/2) * (Real.exp C * (p.right N).w u) :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h.N_pos])) hc.le).trans
        (le_mul_of_one_le_right (by positivity) hw')
    _ = _ := by ring


private lemma ordinary_mean (h : p.RegularAt C N) (t y : ℝ) :
    ‖(p.right N).m t y - p.base.m t y‖ ≤ 2*d * (C*Real.exp C*Real.exp (-N/2)) := by
  let Q := p.right N
  have hQ := (Q.guarded_real t).D_ne y
  have hc := h.C_pos
  have hd : 0 < d := by linarith [p.radius]
  have he : (Q.m t y - p.base.m t y) * Q.D t y =
      ∑ u ∈ Q.S, ((Q.w u - p.base.w u : ℝ) : ℂ) *
        (ek t y u * ((u : ℂ) - p.base.m t y)) := by
    have ha : Q.S = Q.S ∪ p.base.S := by
      change (p.right N).S = (p.right N).S ∪ _
      rw [h.ordinary, Finset.union_idempotent]
    rw [ha, Cloud.variation_sum]
    simp only [← mul_assoc, (p.base.guarded_real t).centered, sub_zero]
    rw [sub_mul, Cloud.m, div_mul_cancel₀ _ hQ, mul_comm (p.base.m _ _)]
    simp only [Cloud.N, Cloud.D, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hQ), ← norm_mul, he, norm_D_real,
    Cloud.Dpos, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun u hu => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, ek_norm, Complex.ofReal_re]
  have hd' : ‖(u : ℂ) - p.base.m t y‖ ≤ 2*d := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (by simpa using h.right_bound u hu)
      (p.base_bound t y))
  have hq := Q.pos u hu
  exact (mul_le_mul (h.weight_bound hu) (mul_le_mul_of_nonneg_left hd' (gk_pos _ _ _).le)
    (mul_nonneg (gk_pos _ _ _).le (norm_nonneg _)) (by unfold Q at hq; positivity)).trans_eq
      (by unfold Q; ring)

lemma scaledRisk_eq (h : p.RegularAt C N) (t y : ℝ) :
    p.scaledRisk N t y = ∑ u ∈ insert 0 p.base.S,
      (p.increment u : ℂ) * (ek t y u *
        ((u : ℂ) - (p.left N).m t y) * ((u : ℂ) - (p.right N).m t y)) := by
  have he : (p.left N).S ∪ (p.right N).S = insert 0 p.base.S := by
    rw [h.left_sites, h.ordinary, Finset.union_eq_left.mpr (Finset.subset_insert _ _)]
  have hv (u : ℝ) : (p.left N).w u - (p.right N).w u = tiny p.base N * p.increment u := by
    rw [h.left_weights, h.right_weights, increment, add_sub_add_left_eq_sub]
    split <;> ring
  rw [scaledRisk, div_eq_iff (Complex.ofReal_ne_zero.mpr (p.tiny_pos N).ne'),
    ← he, Finset.sum_mul]
  calc
    _ = ∑ u ∈ (p.left N).S ∪ (p.right N).S,
        (((p.left N).w u - (p.right N).w u : ℝ) : ℂ) *
          (ek t y u * ((u : ℂ) - (p.left N).m t y) * ((u : ℂ) - (p.right N).m t y)) := by
      rw [Cloud.variation_sum, ((p.left N).guarded_real t).cross y ((p.right N).m t y),
        ((p.right N).guarded_real t).cross y ((p.left N).m t y)]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [hv, Complex.ofReal_mul]; ring


private lemma product_error (h : p.RegularAt C N) (ht : 0 < t) (htN : t ≤ N)
    (y : ℝ) (hu : u ∈ insert 0 p.base.S) :
    ‖((u : ℂ) - (p.left N).m t y) * ((u : ℂ) - (p.right N).m t y) -
      ((u : ℂ) - p.base.m t y) * ((u : ℂ) - p.base.m t y)‖ ≤
      errorCost d C * Real.exp (-N/2) := by
  have hd : 0 ≤ d := by linarith [p.radius]
  have hm := ((p.left N).guarded_real t).m_support hd h.left_bound y
  rw [one_mul] at hm
  have hu' : ‖(u : ℂ)‖ ≤ d := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← h.left_sites] at hu
    exact h.left_bound u hu
  have hl : ‖(u : ℂ) - (p.left N).m t y‖ ≤ 2*d := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hu' hm)
  have hb : ‖(u : ℂ) - p.base.m t y‖ ≤ 2*d := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hu' (p.base_bound t y))
  have he (u a b c : ℂ) :
      (u-a)*(u-b) - (u-c)*(u-c) = (u-a)*(c-b) + (c-a)*(u-c) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_sub_rev (p.base.m t y) ((p.right N).m t y),
    norm_sub_rev (p.base.m t y) ((p.left N).m t y)]
  exact (add_le_add
    (mul_le_mul hl (h.ordinary_mean t y) (norm_nonneg _) (by positivity))
    (mul_le_mul (h.inserted_mean ht htN y) hb (norm_nonneg _) (by positivity))).trans_eq
    (by unfold errorCost; ring)

private lemma linearization (h : p.RegularAt C N) (ht : 0 < t) (htN : t ≤ N)
    (y : ℝ) :
    ‖p.scaledRisk N t y - p.fixedPart t y‖ ≤
      errorCost d C * Real.exp (-N/2) * p.envelope t y := by
  rw [h.scaledRisk_eq, fixedPart, ← Finset.sum_sub_distrib, envelope, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun u hu => ?_
  rw [← mul_sub, mul_assoc (ek _ _ _), mul_assoc (ek _ _ _), ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, ek_norm, Complex.ofReal_re]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.product_error ht htN y hu) (gk_pos _ _ _).le)
    (abs_nonneg _)).trans_eq (by ring)

/-- Two perturbations have the same first variation. Their normalized
difference is exponentially small below the smaller threshold. -/
theorem normalized_diff_small (h : p.RegularAt C N) {M : ℝ} (hM : p.RegularAt C M)
    (hNM : N ≤ M) (ht : 0 < t) (htN : t ≤ N) :
    ‖p.normalized N t - p.normalized M t‖ ≤
      2 * errorCost d C * p.incrementMass * Real.exp (-N/2) := by
  have hc := errorCost_nonneg d h.C_pos
  have h₀ (y : ℝ) : ‖p.scaledRisk N t y - p.scaledRisk M t y‖ ≤
      (2 * errorCost d C * Real.exp (-N/2)) * p.envelope t y := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p.fixedPart t y) _).trans ?_
    rw [norm_sub_rev (p.fixedPart _ _)]
    refine (add_le_add (h.linearization ht htN y)
      (hM.linearization ht (htN.trans hNM) y)).trans ?_
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show -M/2 ≤ -N/2 by linarith)) hc)
      (p.envelope_nonneg t y)
    linarith only [he]
  rw [p.normalized_integral N ht, p.normalized_integral M ht, ← mul_sub,
    ← integral_sub (p.scaledRisk_integrable N ht) (p.scaledRisk_integrable M ht),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hi := norm_integral_le_of_norm_le
    ((p.envelope_int ht).const_mul (2 * errorCost d C * Real.exp (-N/2)))
    (ae_of_all _ h₀)
  rw [integral_const_mul, p.envelope_integral ht] at hi
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  field_simp

end RegularAt

end Pattern

end Inverse

end MMSE
