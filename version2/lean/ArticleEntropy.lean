import ArticleDimension
import VEEquality

/-! # The last statement of Remark 3.5

If two laws on the line with finite second moments have the same MMSE, then the heat flows started
from the laws of `(X,0,…,0)` and `(Y,0,…,0)` have the same entropy at every positive time. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace MMSE.Article
open _root_.Article

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ}

private lemma line_nonneg (μ : Measure ℝ) (t y : ℝ) : 0 ≤ lineDensity μ t y :=
  integral_nonneg fun x => gaussianPDFReal_nonneg x _ y

private lemma line_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : 0 < t) :
    Integrable (lineDensity μ t) ∧ ∫ y, lineDensity μ t y = 1 := by
  have hm : AEStronglyMeasurable (lineDensity μ t) volume := by
    have h : Measurable (Function.uncurry fun y x => gaussianPDFReal x t.toNNReal y) := by
      simp only [gaussianPDFReal]
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have h1 : ∫⁻ y, ENNReal.ofReal (lineDensity μ t y) = 1 := by
    have h := congrArg (fun ρ : Measure ℝ => ρ Set.univ)
      (Heat.smooth_eq_withDensity μ (Real.toNNReal_pos.mpr ht))
    have hp : IsProbabilityMeasure (Heat.smooth μ t.toNNReal) := by
      unfold Heat.smooth
      infer_instance
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hi : Integrable (lineDensity μ t) :=
    (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ (line_nonneg μ t))).mp (by simp [h1])
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (line_nonneg μ t)) hm, h1]
  simp

theorem vector_entropy_eq (k : ℕ) (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (h : ∀ s > 0, mmse μ s = mmse ν s) (ht : 0 < t) :
    -∫ y : Fin (k+1) → ℝ, spaceDensity μ t y * Real.log (spaceDensity μ t y) =
      -∫ y : Fin (k+1) → ℝ, spaceDensity ν t y * Real.log (spaceDensity ν t y) := by
  have e : -(∫ y, lineDensity μ t y * Real.log (lineDensity μ t y)) =
      -(∫ y, lineDensity ν t y * Real.log (lineDensity ν t y)) :=
    (Heat.mmse_iff_entropy hi hj).mp h t ht
  rw [vector_entropy μ ht (line_mass μ ht).1 (line_mass μ ht).2 (Heat.entropy_integrable hi ht),
    vector_entropy ν ht (line_mass ν ht).1 (line_mass ν ht).2 (Heat.entropy_integrable hj ht), e]

#print axioms vector_entropy_eq
end MMSE.Article
