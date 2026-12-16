import VEResidual

/-! # Bounds on the log likelihood and the posterior residual -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat.Information
open Conditioning

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s S : ℝ}

private lemma tangent (M D : ℝ) :
    peak * Real.exp (-M/2) * (1 - (D-M)/2) ≤ peak * Real.exp (-D/2) := by
  have h : 1 - (D-M)/2 ≤ Real.exp ((M-D)/2) := by linarith [Real.add_one_le_exp ((M-D)/2)]
  apply (mul_le_mul_of_nonneg_left h (mul_pos peak_pos (Real.exp_pos _)).le).trans_eq
  rw [mul_assoc,← Real.exp_add,show -M/2+(M-D)/2 = -D/2 by ring]

/-- Jensen's inequality for the negative log likelihood. -/
lemma marginal_lower (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) (p : ℝ × ℝ) :
    peak * Real.exp (-energy μ s p/2) ≤ marginal μ s (√s*p.1+p.2) := by
  let M := energy μ s p
  let b := peak * Real.exp (-M/2)
  have h := residual_int hi s p
  have h' : Integrable (fun a => (residual s p a ^ 2 - M)/2) μ := (h.sub (integrable_const M)).div_const 2
  calc
    _ = ∫ a, b * (1 - (residual s p a ^ 2 - M)/2) ∂μ := by
      rw [integral_const_mul,integral_sub (integrable_const _) h',integral_div,
        integral_sub h (integrable_const _)]
      simp [b,M,energy]
    _ ≤ _ := by
      apply integral_mono (((integrable_const _).sub h').const_mul b) (kernel_sum μ s _).1
      intro a
      change b * (1-(residual s p a ^ 2 - M)/2) ≤ K s a (√s*p.1+p.2)
      rw [K_eq]
      exact tangent M (residual s p a ^ 2)

lemma logLoss_bound (hi : Integrable (fun x : ℝ => x^2) μ) (hs : (√s)^2 ≤ S)
    (p : ℝ × ℝ) : ‖logLoss μ s p‖ ≤ |Real.log peak| + cap μ S p := by
  have hl := Real.log_le_log (mul_pos peak_pos (Real.exp_pos _)) (marginal_lower hi s p)
  rw [Real.log_mul peak_pos.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  have hu := Real.log_le_log (marginal_pos μ _ _) (marginal_bound μ s (√s*p.1+p.2))
  rw [logLoss,Real.norm_eq_abs,abs_neg,abs_le]
  constructor <;> linarith [energy_nonneg μ s p,energy_le hi hs p,
    le_abs_self (Real.log peak),neg_le_abs (Real.log peak)]

lemma logLoss_int (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    Integrable (logLoss μ s) (μ.prod noise) :=
  ((integrable_const |Real.log peak|).add (cap_int hi ((√s)^2))).mono'
    (logLoss_meas μ s).aestronglyMeasurable (ae_of_all _ (logLoss_bound hi le_rfl))

private lemma decreasing_weight (M D : ℝ) :
    peak * Real.exp (-D/2) * (D-M) ≤ peak * Real.exp (-M/2) * (D-M) := by
  rcases le_total M D with h|h
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) peak_pos.le)
      (sub_nonneg.mpr h)
  exact mul_le_mul_of_nonpos_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) peak_pos.le)
    (sub_nonpos.mpr h)

/-- The likelihood decreases with squared residual. Hence conditioning cannot
increase its mean relative to an independent trial input. -/
lemma posterior_energy (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) (p : ℝ × ℝ) :
    (∫ a, K s a (√s*p.1+p.2) * residual s p a ^ 2 ∂μ) ≤
      marginal μ s (√s*p.1+p.2) * energy μ s p := by
  let M := energy μ s p
  let b := peak * Real.exp (-M/2)
  let y := √s*p.1+p.2
  have h := residual_int hi s p
  have hk := (kernel_sum μ s y).1
  have hh : (∫ a, K s a y * residual s p a ^ 2 - K s a y * M ∂μ) ≤
      ∫ a, b * (residual s p a ^ 2 - M) ∂μ := by
    refine integral_mono ((kernel_product h s y).sub (hk.mul_const _))
      ((h.sub (integrable_const _)).const_mul _) (fun a => ?_)
    change K s a y * residual s p a ^ 2 - K s a y * M ≤ b * (residual s p a ^ 2 - M)
    rw [← mul_sub,K_eq]
    exact decreasing_weight M _
  rw [integral_sub (kernel_product h s y) (hk.mul_const _),integral_mul_const,
    integral_const_mul,integral_sub h (integrable_const _)] at hh
  have he : (∫ a, residual s p a ^ 2 ∂μ) - (∫ _ : ℝ, M ∂μ) = 0 := by simp [M,energy]
  rw [he,mul_zero] at hh
  exact sub_nonpos.mp hh

end MMSE.Heat.Information
