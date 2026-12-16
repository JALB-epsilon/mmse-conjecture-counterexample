import VAKernel
import VAInvariant

/-! # Regularity and full support of the smoothed law -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal ContDiff
namespace MMSE.Heat

variable {t : ℝ≥0}

theorem density_contDiff (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ≥0) :
    ContDiff ℝ ∞ (density μ t) :=
  contDiff_iff_contDiffAt.mpr fun _ => (analytic_density μ t _).contDiffAt

theorem volume_ac_smooth (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) :
    volume ≪ smooth μ t := by
  rw [smooth_eq_withDensity μ ht]
  exact withDensity_absolutelyContinuous'
    (density_contDiff μ t).continuous.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (density_pos μ ht y)).ne')

theorem smooth_support (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) :
    (smooth μ t).support = univ := by
  haveI : (smooth μ t).IsOpenPosMeasure :=
    ⟨fun _ ho hn hz => (ho.measure_pos volume hn).ne' (volume_ac_smooth μ ht hz)⟩
  exact Measure.support_eq_univ

/-- Gaussian smoothing produces a positive bounded density, analytic on the
whole real axis. The bound is the peak of the smoothing kernel. -/
theorem smooth_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) :
    ∃ f : ℝ → ℝ, smooth μ t = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      (∀ x, 0 < f x) ∧ (∀ x, f x ≤ (√(2*π*t))⁻¹) ∧ (∀ x, AnalyticAt ℝ f x) :=
  ⟨density μ t,smooth_eq_withDensity μ ht,density_pos μ ht,density_bound μ t,
    analytic_density μ t⟩

theorem smooth_entire_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) :
    ∃ (f : ℝ → ℝ) (F : ℂ → ℂ),
      smooth μ t = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      (∀ x, 0 < f x) ∧ (∀ x, f x ≤ (√(2*π*t))⁻¹) ∧
      (∀ z, AnalyticAt ℂ F z) ∧ (∀ x : ℝ, F x = (f x : ℂ)) :=
  ⟨density μ t,extension μ t,smooth_eq_withDensity μ ht,density_pos μ ht,density_bound μ t,
    analytic_extension μ t,extension_real μ t⟩

end MMSE.Heat
