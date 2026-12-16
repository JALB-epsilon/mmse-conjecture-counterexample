import UCounterexample
import NHeatPublic

/-! # Negation of the published MMSE conjecture on the canonical Gaussian channels -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Inverse Heat

/-- Negation of Conjecture 1 of Guo, Wu, Shamai and Verdú, even restricted to
centered, unit-variance laws. The risks use independent standard Gaussian
coordinates on the canonical product spaces. -/
theorem conjecture_one_false :
    ¬ ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => x^2) μ → Integrable (fun x : ℝ => x^2) ν →
      (∫ x, x ∂μ) = 0 → (∫ x, x ∂ν) = 0 →
      (∫ x, x^2 ∂μ) = 1 → (∫ x, x^2 ∂ν) = 1 →
      let P := μ.prod (gaussianReal 0 1)
      let Q := ν.prod (gaussianReal 0 1)
      let X := fun w : ℝ × ℝ => w.1
      let Z := fun w : ℝ × ℝ => w.2
      (∀ s : ℝ, 0 ≤ s →
        let Y := fun w : ℝ × ℝ => √s * X w + Z w
        (∫ w, (X w - P[X | MeasurableSpace.comap Y inferInstance] w)^2 ∂P) =
        (∫ w, (X w - Q[X | MeasurableSpace.comap Y inferInstance] w)^2 ∂Q)) ↔
      (ν = μ ∨ ν = μ.map (fun x => -x)) := by
  intro h
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',he,hn,_⟩ := normalized_failure
  apply hn
  have hc := h μ ν hi hj hm hm' hv hv'
  rcases hc.mp (fun s hs => ((canonical hi).formula s).2.trans
    ((he s hs).trans ((canonical hj).formula s).2.symm)) with hc|hc
  · exact ⟨0,1,Or.inl rfl,by simpa using hc⟩
  · exact ⟨0,-1,Or.inr rfl,by simpa using hc⟩

end MMSE
