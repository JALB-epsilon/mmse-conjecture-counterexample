import VABase

/-! # The positive density of a Gaussian smoothing -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ≥0}

/-- The Gaussian mixture density of the smoothed law. -/
def density (μ : Measure ℝ) (t : ℝ≥0) (y : ℝ) :=
  ∫ x, gaussianPDFReal x t y ∂μ

lemma pdf_bound (x y : ℝ) (t : ℝ≥0) :
    gaussianPDFReal x t y ≤ (√(2*π*t))⁻¹ := by
  rw [gaussianPDFReal_def]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

lemma pdf_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ≥0) (y : ℝ) :
    Integrable (fun x => gaussianPDFReal x t y) μ := by
  refine (integrable_const ((√(2*π*t))⁻¹ : ℝ)).mono' ?_ ?_
  · simp only [gaussianPDFReal]; fun_prop
  · exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact pdf_bound x y t

theorem density_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ≥0) (y : ℝ) :
    density μ t y ≤ (√(2*π*t))⁻¹ := by
  refine (integral_mono (pdf_integrable μ t y) (integrable_const _)
    (fun x => pdf_bound x y t)).trans_eq ?_
  simp

theorem density_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) (y : ℝ) :
    0 < density μ t y := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => gaussianPDFReal_nonneg x t y) (pdf_integrable μ t y)).mpr
  have he : Function.support (fun x => gaussianPDFReal x t y) = univ :=
    eq_univ_of_forall fun x => (gaussianPDFReal_pos x t y ht.ne').ne'
  rw [he,measure_univ]
  exact one_pos

lemma smooth_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ≥0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    smooth μ t s = ∫⁻ x, gaussianReal x t s ∂μ := by
  rw [smooth,Measure.conv,Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  refine lintegral_congr fun x => ?_
  change gaussianReal 0 t ((fun y => x+y) ⁻¹' s) = _
  rw [← Measure.map_apply (by fun_prop) hs,gaussianReal_map_const_add,zero_add]

theorem smooth_eq_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) :
    smooth μ t = volume.withDensity (fun y => ENNReal.ofReal (density μ t y)) := by
  ext s hs
  rw [smooth_apply μ t hs,withDensity_apply _ hs]
  simp_rw [gaussianReal_apply _ ht.ne']
  have hm : Measurable (Function.uncurry (fun x y => gaussianPDF x t y)) := by
    simp only [gaussianPDF,gaussianPDFReal]
    fun_prop
  rw [lintegral_lintegral_swap (f:=fun x y => gaussianPDF x t y) hm.aemeasurable]
  exact lintegral_congr fun y =>
    (ofReal_integral_eq_lintegral_ofReal (pdf_integrable μ t y)
      (ae_of_all _ fun x => gaussianPDFReal_nonneg x t y)).symm

theorem smooth_ac (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) :
    smooth μ t ≪ volume := by
  rw [smooth_eq_withDensity μ ht]
  exact withDensity_absolutelyContinuous _ _

theorem smooth_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) :
    NoAtoms (smooth μ t) :=
  ⟨fun x => smooth_ac μ ht (measure_singleton x)⟩

end MMSE.Heat
