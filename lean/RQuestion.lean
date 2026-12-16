import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # The scalar Gaussian channel, stated independently of the proof

This file imports Mathlib alone. The two inputs and a common standard normal
noise are random variables on one probability space. We restrict the proposed
universal assertion to square-integrable inputs. -/

open MeasureTheory ProbabilityTheory
open scoped Real

namespace Referee

/-- Guo, Wu, Shamai and Verdú, Conjecture 1, on square-integrable inputs. -/
def GaussianChannelConjecture : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y Z : Ω → ℝ),
    Measurable X → Measurable Y → Measurable Z →
    MemLp X 2 P → MemLp Y 2 P →
    (∫ ω, X ω ∂P) = 0 → (∫ ω, Y ω ∂P) = 0 →
    HasLaw Z (gaussianReal 0 1) P →
    IndepFun (fun ω => (X ω,Y ω)) Z P →
    ((∀ s : ℝ, 0 ≤ s →
      let A := fun ω => √s * X ω + Z ω
      let B := fun ω => √s * Y ω + Z ω
      (∫ ω, (X ω - P[X | MeasurableSpace.comap A inferInstance] ω)^2 ∂P) =
      (∫ ω, (Y ω - P[Y | MeasurableSpace.comap B inferInstance] ω)^2 ∂P)) ↔
    (IdentDistrib Y X P P ∨ IdentDistrib Y (fun ω => -X ω) P P))

end Referee
