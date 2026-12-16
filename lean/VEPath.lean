import VESlope

/-! # Differentiation along the noisy observation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat.Information
open Conditioning

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {u s : ℝ}

private def kernelD (p : ℝ × ℝ) (s a : ℝ) :=
  -(K s a (√s*p.1+p.2) * (residual s p a * (p.1-a)))/(2*√s)

private lemma kernel_path (hs : 0 < s) (p : ℝ × ℝ) (a : ℝ) :
    HasDerivAt (fun v => K v a (√v*p.1+p.2)) (kernelD p s a) s := by
  have hd := Real.hasDerivAt_sqrt hs.ne'
  have he := ((hd.mul_const p.1).add_const p.2).sub (hd.mul_const a)
  have hf := ((((he.pow 2).neg).div_const 2).exp).const_mul peak
  simp only [kernelD,K_eq,residual]
  unfold peak at hf
  convert hf using 1
  norm_num
  ring

private lemma kernelD_bound (hu : 0 < u) (hs : u ≤ s) (p : ℝ × ℝ) (a : ℝ) :
    ‖kernelD p s a‖ ≤ peak * |p.1-a| / (2*√u) := by
  rw [kernelD,norm_div,norm_neg,Real.norm_eq_abs (2*√s),abs_of_nonneg (by positivity)]
  exact div_le_div₀ (mul_nonneg peak_pos.le (abs_nonneg _))
    (direction_bound s a p.1 (√s*p.1+p.2)) (by positivity) (by gcongr)

lemma marginal_path (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 < s)
    (p : ℝ × ℝ) :
    HasDerivAt (fun v => marginal μ v (√v*p.1+p.2))
      (-(direction μ s p.1 (√s*p.1+p.2))/(2*√s)) s := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun v a => K v a (√v*p.1+p.2)) (F':=kernelD p)
    (Ici_mem_nhds (show s/2 < s by linarith))
    (.of_forall fun v => (kernel_sum μ v _).1.aestronglyMeasurable)
    (kernel_sum μ s _).1 (by unfold kernelD; simp only [K_eq,residual]; fun_prop)
    (ae_of_all _ (fun a _ hv => kernelD_bound (half_pos hs) hv p a))
    (((distance_int hi p.1).const_mul peak).div_const (2*√(s/2)))
    (ae_of_all _ fun a _ hv => kernel_path ((half_pos hs).trans_le hv) p a)
  have he : (∫ a, kernelD p s a ∂μ) = -(direction μ s p.1 (√s*p.1+p.2))/(2*√s) := by
    unfold kernelD
    rw [integral_div,integral_neg]
    rfl
  rw [← he]
  exact h.2

def sampleSlope (μ : Measure ℝ) (s : ℝ) (p : ℝ × ℝ) :=
  slope μ s (p.1,√s*p.1+p.2)

lemma logLoss_deriv (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 < s) (p : ℝ × ℝ) :
    HasDerivAt (fun v => logLoss μ v p) (sampleSlope μ s p) s := by
  have hd := ((marginal_path hi hs p).log (marginal_pos μ _ _).ne').neg
  simpa only [neg_div,neg_neg,div_div,logLoss,sampleSlope,slope] using hd

/-- Both the derivative and its integral are computed with the input and noise
held fixed on the canonical product probability space. -/
lemma outputEntropy_path (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 < s) :
    Integrable (sampleSlope μ s) (μ.prod noise) ∧
    HasDerivAt (outputEntropy μ) (∫ p, sampleSlope μ s p ∂μ.prod noise) s := by
  have hm : Measurable (sampleSlope μ s) :=
    (slope_meas μ s).comp (f:=fun p : ℝ × ℝ => (p.1,√s*p.1+p.2)) (by fun_prop)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=logLoss μ) (F':=sampleSlope μ)
    (Icc_mem_nhds (show s/2 < s by linarith) (show s < 2*s by linarith))
    (.of_forall fun v => (logLoss_meas μ v).aestronglyMeasurable)
    (logLoss_int hi s) hm.aestronglyMeasurable
    (ae_of_all _ fun p _ hv => slope_bound hi (half_pos hs) hv.1 hv.2 p)
    (slope_majorant_int hi (s/2) (2*s))
    (ae_of_all _ fun p _ hv => logLoss_deriv hi ((half_pos hs).trans_le hv.1) p)

end MMSE.Heat.Information
