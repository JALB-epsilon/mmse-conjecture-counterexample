import VEConversion

/-! # The entropy derivative and its high-noise normalization -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat
open Information

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ}

/-- The de Bruijn derivative in posterior-variance form. -/
theorem entropy_deriv (hi : Integrable (fun x : ℝ => x^2) μ) (ht : 0 < t) :
    HasDerivAt (entropy μ) ((1/t - mmse μ (1/t)/t^2)/2) t := by
  have hr : HasDerivAt (fun v : ℝ => 1/v) (-1/t^2) t := by
    simp only [one_div]
    exact (hasDerivAt_id' t).inv ht.ne'
  have hd := ((outputEntropy_deriv hi (one_div_pos.mpr ht)).comp t hr).add
    ((Real.hasDerivAt_log ht.ne').div_const 2)
  rw [show (1/t - mmse μ (1/t)/t^2)/2 =
    mmse μ (1/t)/2 * (-1/t^2) + t⁻¹/2 by ring]
  exact hd.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun _ hv => entropy_eq hi hv)

lemma standard_entropy (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    outputEntropy μ 0 = (Real.log (2*π)+1)/2 := by
  rw [outputEntropy_zero]
  have he : (fun z : ℝ => -Real.log (Information.peak * Real.exp (-z^2/2))) =
      fun z => Real.log (2*π)/2 + z^2/2 := by
    funext z
    rw [Real.log_mul Information.peak_pos.ne' (Real.exp_pos _).ne',Real.log_exp,
      Information.peak,Real.log_inv,Real.log_sqrt (by positivity : 0 ≤ 2*π)]
    ring
  have h : Integrable (fun z : ℝ => z^2) noise :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  rw [he,integral_add (integrable_const _) (h.div_const 2),
    integral_const,probReal_univ,one_smul,integral_div,noise,Conditioning.second_gaussian]
  norm_num
  ring

/-- Once the scaling term is removed, high-noise entropy tends to the
entropy of a standard Gaussian. -/
theorem entropy_asymptotic (hi : Integrable (fun x : ℝ => x^2) μ) :
    Tendsto (fun t : ℝ => entropy μ t - Real.log t / 2) atTop
      (𝓝 ((Real.log (2*π)+1)/2)) := by
  have ht : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero
  rw [← standard_entropy μ]
  apply ((outputEntropy_cont_zero hi).tendsto.comp ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [entropy_eq hi ht,add_sub_cancel_right]
  rfl

theorem entropy_sub_tendsto (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) :
    Tendsto (fun t => entropy μ t - entropy ν t) atTop (𝓝 0) := by
  simpa only [sub_self,sub_sub_sub_cancel_right] using
    (entropy_asymptotic hi).sub (entropy_asymptotic hj)

end MMSE.Heat
