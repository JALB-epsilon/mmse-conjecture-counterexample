import UBWeight

/-! # The contribution below the junction of the two contours -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d} {j : ℕ}

def totalCost (d C : ℝ) := 2 * (d+(4*C+1)*d)^2 * C

def shortCost (k : ℕ) (d C : ℝ) :=
  (totalCost d C + Cloud.cancellationCost * 2^4 * C) * d^k

def segmentCost (k : ℕ) (d C K : ℝ) := shortCost k d C * Real.exp (slack K)

namespace RegularAt

lemma total_nonneg (h : p.RegularAt C N) : 0 ≤ totalCost d C := by
  have := h.C_pos
  unfold totalCost
  positivity

lemma short_ge (h : p.RegularAt C N) : totalCost d C ≤ shortCost k d C := by
  have := Cloud.cancellationCost_pos
  have := h.C_pos
  refine (le_add_of_nonneg_right (by positivity :
    0 ≤ Cloud.cancellationCost * 2^4 * C)).trans ?_
  exact le_mul_of_one_le_right (by have := h.total_nonneg; positivity)
    (one_le_pow₀ p.radius)

lemma short_nonneg (h : p.RegularAt C N) : 0 ≤ shortCost k d C :=
  h.total_nonneg.trans h.short_ge

lemma segment_nonneg (h : p.RegularAt C N) (K : ℝ) : 0 ≤ segmentCost k d C K :=
  mul_nonneg h.short_nonneg (Real.exp_pos _).le

lemma total_raw (h : p.RegularAt C N) (hs : Sector C s) (ht : s.re < 7*N/4) :
    ‖p.complexDiff N s‖ ≤ totalCost d C * ‖s‖ := by
  have hR := (h.right.guarded hs).mono (show 2*C ≤ 4*C+1 by linarith [h.C_pos])
  have hu := (h.full_guard hs ht).B_variation hR hs.pos hs.norm_le
    (by linarith [p.radius] : 0 ≤ d) h.left_bound h.right_bound
  have hv := h.diff.trans (mul_le_of_le_one_right h.C_pos.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.N_pos.le)))
  refine hu.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_)
  unfold totalCost
  ring


lemma short_raw (h : p.RegularAt C N) (hs : Sector C s) (ht : s.re < 7*N/4) (hl : ‖s‖ ≤ 1)
    (hj : 2*j ≤ k) :
    ‖p.complexDiff N s‖ ≤ shortCost k d C * N^4 * ‖s‖^j := by
  have hn := h.N_pos
  have hc := h.C_pos
  have hd' : 0 < d := by linarith [p.radius]
  have he := Cloud.cancellationCost_pos
  have hv := h.total_nonneg
  let L := Cloud.cancellationCost * 2^4 * C
  have hL : 0 < L := by unfold L; positivity
  have hm : ‖p.complexDiff N s‖ ≤ (totalCost d C + L) * N^4 * (√‖s‖*d)^k := by
    rcases le_total (√‖s‖*d) 1 with hd|hd
    · have hl' := (h.full_guard hs ht).mono
        (show 4*C+1 ≤ 2*(N+C) by linarith [h.level,h.large])
      have hr' := (h.right.guarded hs).mono (show 2*C ≤ 2*(N+C) by linarith)
      refine (h.small_raw hs.pos hs.norm_le hl' hr' hd).trans ?_
      calc
        _ ≤ Cloud.cancellationCost * (2*N)^4 * (√‖s‖*d)^k * C :=
          mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn.le)))
            (by positivity)
        _ = L * N^4 * (√‖s‖*d)^k := by unfold L; ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hv

    · have hu := (h.total_raw hs ht).trans (mul_le_of_le_one_right hv hl)
      exact hu.trans ((le_add_of_nonneg_right hL.le).trans
        ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n:=4) h.N_ge)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd))))
  have hg := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hl) hj
  rw [pow_mul,Real.sq_sqrt (norm_nonneg _)] at hg
  rw [mul_pow] at hm
  calc
    _ ≤ _ := hm
    _ ≤ (totalCost d C + L) * N^4 * (‖s‖^j*d^k) := by gcongr
    _ = _ := by unfold shortCost L; ring


lemma segment_raw (h : p.RegularAt C N) (hk : 2*(K+2) < (k:ℝ))
    (hζ : |ζ.im| ≤ K) (hs : Sector C s) (ht : s.re ≤ start N) :
    ‖Mellin.weighted ζ (p.complexDiff N) s‖ ≤
      segmentCost k d C K * N^4 * Real.exp (N/100) * Real.exp (ζ.re * s.arg) := by
  have ht' : s.re < 7*N/4 := by unfold start at ht; linarith [h.N_pos]
  have hL := h.short_nonneg
  have hn := h.N_pos
  have he : 1 ≤ Real.exp (N/100) := Real.one_le_exp_iff.mpr (by positivity)
  rcases le_total ‖s‖ 1 with hl|hl
  · let j := ⌈K+1⌉₊
    have hj : 2*j ≤ k := by
      have htj := Nat.ceil_lt_add_one (show 0 ≤ K+1 by linarith [abs_nonneg ζ.im])
      have hj' : (2:ℝ)*j ≤ k := by unfold j; linarith
      exact_mod_cast hj'
    have hu := weighted_small (mul_nonneg hL (by positivity)) hs.norm_pos hl hζ
      (Nat.le_ceil _) (h.short_raw hs ht' hl hj)
    refine hu.trans (mul_le_mul_of_nonneg_right
      (le_trans ?_ (le_mul_of_one_le_right
        (mul_nonneg (h.segment_nonneg K) (by positivity)) he)) (by positivity))
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hL (Real.one_le_exp_iff.mpr (slack_nonneg K))) (by positivity)
  · have hu := weighted_large h.total_nonneg hl hs.norm_le hζ (h.total_raw hs ht')
    rw [Real.exp_add,Real.exp_add,← mul_assoc,← mul_assoc] at hu
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by unfold start at ht; linarith))
      (by positivity) (mul_nonneg (h.segment_nonneg K) (by positivity))
    exact (mul_le_mul_of_nonneg_right h.short_ge (by positivity)).trans
      (le_mul_of_one_le_right (h.segment_nonneg K) (one_le_pow₀ h.N_ge))


lemma segment (h : p.RegularAt C N) (hk : 2*(K+2) < (k:ℝ)) (hζ : Tilt C K N ζ) :
    IntegrableOn (fun x : ℝ => Mellin.weighted ζ (p.complexDiff N) x) (Ioc 0 (start N)) ∧
    ‖(∫ x : ℝ in Ioc 0 (start N), Mellin.weighted ζ (p.complexDiff N) x) -
      up (Mellin.weighted ζ (p.complexDiff N)) (start N) height‖ ≤
        3 * segmentCost k d C K * N^5 * Real.exp (-9*N/4) := by
  let L := segmentCost k d C K * N^4 * Real.exp (N/100)
  let F := Mellin.weighted ζ (p.complexDiff N)
  have hn := h.N_pos
  have hv := h.segment_nonneg K
  have hL : 0 ≤ L := by unfold L; positivity
  have ha (x : ℝ) (hx : x ∈ Ioc 0 (start N)) : Along F (steep N) x := by
    refine hζ.along hx.1 fun s hs ht => h.analytic hs ?_
    have hu := hx.2
    unfold start at hu
    linarith
  have hb (x : ℝ) (hx : x ∈ Ioc 0 (start N)) (s : ℂ) (hs : Sector C s) (he : s.re = x) :
      ‖F s‖ ≤ L * Real.exp (ζ.re * s.arg) :=
    h.segment_raw hk hζ.im hs (he.trans_le hx.2)

  obtain ⟨hi,hu⟩ := rotate_low hζ.start_pos hζ.pos.le
    (show 0 ≤ 2*L*Real.exp (-5*N/2) by positivity) ha
    (fun x hx _ ht => hζ.line_le hx.1 ht hL (hb x hx))
    (fun x hx => hζ.bent_le hx.1 hL (hb x hx))
  rw [corner,hζ.height_eq] at hu
  refine ⟨hi,hu.trans ?_⟩
  calc
    _ = 3 * segmentCost k d C K * N^5 * Real.exp (N/100 + -5*N/2) := by
      rw [Real.exp_add]; unfold L start; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

end RegularAt

end Pattern

end Inverse

end MMSE
