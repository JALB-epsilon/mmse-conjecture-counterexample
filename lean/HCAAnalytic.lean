import HCABound

/-! # Positive signal analyticity for every finite law -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Low

namespace Positive

variable {s : ℝ}

private lemma scaled_integral (A : Model) (hs : 0 < s) :
    (∫ y : ℝ, integrand A s y).re = √s * √(2*π) * blockMM A.S A.p s := by
  let f (y : ℝ) := integrand A s y
  have h : (∫ y : ℝ, integrand A s y) = (√s : ℂ) * ∫ y : ℝ, f (√s * y) := by
    have hp := Real.sqrt_pos.mpr hs
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp)]
    erw [Complex.real_smul, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  rw [h]
  simp only [f, integrand, cost_scaled A hs]
  erw [integral_complex_ofReal, integral_const_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
    ← mul_assoc]
  rfl

private lemma sqrt_analytic (hs : 0 < s) : AnalyticAt ℝ Real.sqrt s := by
  have h : AnalyticAt ℝ (fun t => Real.log t * (1/2)) s :=
    (analyticAt_log hs).mul analyticAt_const
  refine h.rexp.congr ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  rw [Function.comp_apply, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

lemma block_analytic (A : Model) (hs : 0 < s) : AnalyticAt ℝ (blockMM A.S A.p) s := by
  have h : AnalyticAt ℝ (fun t => √t * √(2*π)) s :=
    (sqrt_analytic hs).mul analyticAt_const
  refine ((integral_analytic A hs).re_ofReal.fun_div h (by positivity)).congr ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have ht' : 0 < t := ht
  rw [scaled_integral A ht', mul_div_cancel_left₀ _ (by positivity)]

end Positive

/-- For every finite input law, the MMSE is real analytic at each positive signal level. -/
theorem finite_analytic {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ.support.Finite)
    {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ (mmse μ) s := by
  by_cases h : ∃ x ∈ μ.support, ∃ z ∈ μ.support, x < z
  · obtain ⟨A, ha⟩ := exists_centered_model hμ h
    rw [← funext ha.2]
    exact Positive.block_analytic A hs
  obtain ⟨a, ha⟩ := singleton_support h
  have he : mmse μ = fun _ => 0 := by
    funext t
    rw [mmse_block (finite_second hμ) ha (finite_mass ha),
      singleton_value (finite_mass ha a (Finset.mem_singleton_self a))]
  rw [he]
  exact analyticAt_const

end MMSE
