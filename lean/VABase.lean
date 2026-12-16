import MCanonical

/-! # Gaussian smoothing of input laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat

/-- Convolution with a centered Gaussian of variance t. -/
def smooth (μ : Measure ℝ) (t : ℝ≥0) : Measure ℝ := μ ∗ gaussianReal 0 t

instance smooth_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ≥0) :
    IsProbabilityMeasure (smooth μ t) := by unfold smooth; infer_instance

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem memLp_smooth (hμ : MemLp id 2 μ) (t : ℝ≥0) :
    MemLp id 2 (smooth μ t) := by
  have h₁ := hμ.comp_measurePreserving (measurePreserving_fst (ν:=gaussianReal 0 t))
  have h₂ := (memLp_id_gaussianReal' (μ:=0) (v:=t) 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_snd (μ:=μ))
  rw [smooth,Measure.conv,memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact h₁.add h₂

theorem integrable_sq_smooth (hμ : Integrable (fun x : ℝ => x^2) μ) (t : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (smooth μ t) :=
  (memLp_smooth ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hμ) t).integrable_sq

end MMSE.Heat
