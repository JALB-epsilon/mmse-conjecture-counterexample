import VEPath

/-! # The derivative of the standardized output entropy -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat.Information
open Conditioning

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}

private lemma affine (hi : Integrable (fun x : ℝ => x^2) μ) (s y A B : ℝ) :
    Integrable (fun x => K s x y * ((x-average μ s y)*A + B)) μ ∧
    (∫ x, K s x y * ((x-average μ s y)*A + B) ∂μ) = marginal μ s y * B := by
  let m := average μ s y
  have h := kernel_product (((second hi).integrable (by norm_num)).sub (integrable_const m)) s y
  have h' := (kernel_sum μ s y).1
  have he : (fun x => K s x y * ((x-average μ s y)*A + B)) =
      fun x => K s x y*(x-m)*A + K s x y*B := by funext x; unfold m; ring
  rw [he]
  refine ⟨(h.mul_const _).add (h'.mul_const _),?_⟩
  erw [integral_add (h.mul_const _) (h'.mul_const _),integral_mul_const,
    (posterior hi s y m).mpr rfl,zero_mul,zero_add,integral_mul_const]
  rfl

/-- Resolving the directional derivative into a centered term and the
conditional squared error. -/
lemma direction_eq (hi : Integrable (fun x : ℝ => x^2) μ) (s x y : ℝ) :
    direction μ s x y = (x-average μ s y)*((y-√s*average μ s y)*marginal μ s y) +
      √s*risk μ s y := by
  let m := average μ s y
  let A := -(y-√s*m)-√s*(x-m)
  let B := (x-m)*(y-√s*m)
  have he : (fun a => K s a y * ((y-√s*a)*(x-a))) =
      fun a => K s a y * ((a-m)*A + B) + √s*(K s a y*(a-m)^2) := by
    funext a
    unfold A B
    ring
  obtain ⟨hf,hh⟩ := affine hi s y A B
  rw [direction,he,integral_add hf ((cost_int hi s y m).const_mul _),hh,integral_const_mul]
  change marginal μ s y * ((x-m)*(y-√s*m)) + √s*risk μ s y =
    (x-m)*((y-√s*m)*marginal μ s y) + √s*risk μ s y
  ring

lemma slope_integral (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 < s) (y : ℝ) :
    (∫ x, K s x y * slope μ s (x,y) ∂μ) = risk μ s y / 2 := by
  simp only [slope,direction_eq hi,← mul_div_assoc]
  rw [integral_div,(affine hi s y _ _).2]
  have hp := marginal_pos μ s y
  field_simp

/-- The I–MMSE derivative for standardized additive Gaussian noise. -/
theorem outputEntropy_deriv (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 < s) :
    HasDerivAt (outputEntropy μ) (mmse μ s / 2) s := by
  obtain ⟨hint,hd⟩ := outputEntropy_path hi hs
  have he : (∫ p, sampleSlope μ s p ∂μ.prod noise) = mmse μ s / 2 := by
    refine ((canonical hi).transform s (slope_meas μ s) hint).2.trans ?_
    simp_rw [slope_integral hi hs]
    rw [integral_div,mmse]
  rwa [he] at hd

lemma outputEntropy_cont_zero (hi : Integrable (fun x : ℝ => x^2) μ) :
    ContinuousAt (outputEntropy μ) 0 := by
  have hc : ContinuousAt (fun s : ℝ => (√s)^2) 0 := by fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝 0, (√s)^2 < 1 :=
    hc.eventually_lt continuousAt_const (by norm_num)
  exact tendsto_integral_filter_of_dominated_convergence (F:=logLoss μ) (f:=logLoss μ 0) _
    (.of_forall fun s => (logLoss_meas μ s).aestronglyMeasurable)
    (he.mono fun _ hs => ae_of_all _ (logLoss_bound hi hs.le))
    ((integrable_const |Real.log peak|).add (cap_int hi 1))
    (ae_of_all _ fun p => (logLoss_cont μ p).continuousAt)

lemma outputEntropy_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    outputEntropy μ 0 = ∫ z, -Real.log (peak * Real.exp (-z^2/2)) ∂noise := by
  have he : logLoss μ 0 = fun p : ℝ × ℝ => -Real.log (peak * Real.exp (-p.2^2/2)) := by
    funext p
    simp [logLoss,marginal,K_eq,peak]
  rw [outputEntropy,he,integral_fun_snd (fun z => -Real.log (peak * Real.exp (-z^2/2)))]
  simp

end MMSE.Heat.Information
