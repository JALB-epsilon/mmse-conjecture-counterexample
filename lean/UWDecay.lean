import UFConversion

/-! # Weighted Fourier decay outside a quadratic frequency window -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse

variable {A K b L B C X ω : ℝ} {F : ℂ → ℂ}

private lemma half_loss (hL : 0 < L) (hC : 0 < C) (hX : 0 ≤ X) {θ : ℝ}
    (hθ : 0 < θ) (hw : π/θ ≤ C*L) (hω : X*L^2 ≤ |ω|) :
    3*X/(2*C)*L ≤ θ/2 * |ω| := by
  have h₁ : 3 ≤ C*L*θ := Real.pi_gt_three.le.trans ((div_le_iff₀ hθ).mp hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ θ/2))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*C)]
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hX hL.le)]

lemma LogBound.far_decay (h : LogBound A K b F)
    (hL : 0 < L) (hC : 0 < C) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hB : 2*b ≤ Real.exp (B*L)) (hw : π/width A ≤ C*L) (hω : X*L^2 ≤ |ω|) :
    cost ω * ‖trans F ω‖ ≤ Real.exp ((2*C+B-3*X/(2*C))*L) := by
  have hd := h.decay (ζ:=ω) (by simpa using hK)
  rw [Complex.ofReal_re] at hd
  have ht := width_pos h.large
  have hp : π/(width A/2) ≤ 2*(C*L) := by
    rw [div_div_eq_mul_div,mul_comm π,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  have he := (weight_balance (half_pos ht) ω).trans hp
  have hl := half_loss hL hC hX ht hw hω
  refine (mul_le_mul_of_nonneg_left (hd.trans
    (mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _))) (cost_pos _).le).trans ?_
  rw [cost,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

end MMSE.Inverse
