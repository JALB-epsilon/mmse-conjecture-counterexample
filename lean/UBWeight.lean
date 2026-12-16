import UBTilt

/-! # Mellin bounds on the rotated contour -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Mellin

open Complex (I)
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {j : ℕ} {L : ℝ}

lemma weighted_analytic (ζ : ℂ) (hp : 0 < s.re) (hF : AnalyticAt ℂ F s) :
    AnalyticAt ℂ (weighted ζ F) s :=
  (cpow_analytic hp _).mul hF

lemma weighted_factor (hs : 0 < ‖s‖) (ζ : ℂ) (j : ℕ)
    (hF : ‖F s‖ ≤ L * ‖s‖^j) :
    ‖weighted ζ F s‖ ≤
      L * Real.exp (Real.log ‖s‖ * (ζ.im - 1 + j) + ζ.re * s.arg) := by
  rw [weighted,norm_mul]
  refine (mul_le_mul_of_nonneg_left hF (norm_nonneg _)).trans_eq ?_
  rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp hs),Complex.norm_exp,Complex.mul_re,
    Complex.log_re,Complex.log_im]
  have he : ‖s‖^j = Real.exp ((j:ℝ)*Real.log ‖s‖) := by
    rw [Real.exp_nat_mul,Real.exp_log hs]
  rw [he,mul_left_comm,← Real.exp_add]
  congr 2
  simp
  ring

lemma weighted_small (hL : 0 ≤ L) (hs : 0 < ‖s‖) (hl : ‖s‖ ≤ 1)
    (hζ : |ζ.im| ≤ K) (hj : K+1 ≤ (j:ℝ)) (hF : ‖F s‖ ≤ L * ‖s‖^j) :
    ‖weighted ζ F s‖ ≤ L * Real.exp (ζ.re * s.arg) := by
  refine (weighted_factor hs ζ j hF).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL)
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hs.le hl) (by linarith [(abs_le.mp hζ).1]))

lemma weighted_large (hL : 0 ≤ L) (hl : 1 ≤ ‖s‖) (hu : ‖s‖ ≤ 2*x)
    (hζ : |ζ.im| ≤ K) (hF : ‖F s‖ ≤ L * ‖s‖) :
    ‖weighted ζ F s‖ ≤ L * Real.exp (slack K + x/1000 + ζ.re * s.arg) := by
  have h0 : 0 < ‖s‖ := by linarith
  have h : 0 < |K|+1 := by positivity
  have ht := Real.log_le_sub_one_of_pos (show 0 < ‖s‖/(8000*(|K|+1)) by positivity)
  rw [Real.log_div h0.ne' (by positivity)] at ht
  have h₁ : (|K|+1) * (‖s‖/(8000*(|K|+1))) = ‖s‖/8000 := by field_simp
  refine (weighted_factor h0 ζ 1 (F:=F) (L:=L) (by simpa using hF)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ?_ le_rfl)) hL)
  calc
    _ ≤ Real.log ‖s‖ * (|K|+1) := mul_le_mul_of_nonneg_left
      (by push_cast; linarith [(abs_le.mp hζ).2,le_abs_self K]) (Real.log_nonneg hl)
    _ ≤ _ := by
      unfold slack
      linarith [mul_le_mul_of_nonneg_left ht h.le]

lemma slack_nonneg (K : ℝ) : 0 ≤ slack K :=
  mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg K]))


namespace Tilt

lemma along (h : Tilt C K N ζ) (hx : 0 < x)
    (hF : ∀ s : ℂ, Sector C s → s.re < 11*x/10 → AnalyticAt ℂ F s) :
    Along (weighted ζ F) (steep N) x := by
  refine ⟨2*steep N*x, ?_, fun s hs => ?_⟩
  · rw [abs_of_pos (mul_pos h.pos hx)]
    nlinarith [mul_pos h.pos hx]
  · obtain ⟨h₁, h₂⟩ := h.sector hx hs
    exact (weighted_analytic ζ h₁.pos (hF s h₁ h₂)).differentiableAt.differentiableWithinAt

lemma line_le (h : Tilt C K N ζ) (hx : 0 < x) (ht : t ∈ Icc (-(steep N*x)) 0)
    (hL : 0 ≤ L)
    (hF : ∀ s : ℂ, Sector C s → s.re = x → ‖F s‖ ≤ L * Real.exp (ζ.re * s.arg)) :
    ‖F (line x t)‖ ≤ L := by
  exact (hF _ (h.on_line hx ht) (line_re _ _)).trans
    (mul_le_of_le_one_right hL (Real.exp_le_one_iff.mpr (h.attenuate hx ht.2)))

lemma bent_le (h : Tilt C K N ζ) (hx : 0 < x) (hL : 0 ≤ L)
    (hF : ∀ s : ℂ, Sector C s → s.re = x → ‖F s‖ ≤ L * Real.exp (ζ.re * s.arg)) :
    ‖bent F (steep N) x‖ ≤ 2*L * Real.exp (-5*N/2) := by
  have hs := h.on_line hx (left_mem_Icc.mpr (neg_nonpos.mpr (mul_pos h.pos hx).le))
  have hu := hF _ hs (line_re _ _)
  rw [bent,norm_mul,mul_comm, mul_assoc]
  exact mul_le_mul h.dir_bound (hu.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (h.discount hx)) hL)) (norm_nonneg _) (by norm_num)

end Tilt

end Mellin

end Inverse

end MMSE
