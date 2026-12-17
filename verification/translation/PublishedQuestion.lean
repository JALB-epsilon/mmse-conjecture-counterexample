import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The conditional-expectation version of the published question

Equations (3)–(5) and Conjecture 1 in https://arxiv.org/pdf/1004.3332.
The inputs are X and Y. Their respective noises are N and W.
This question only imports Mathlib. There is no second-moment assumption.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PublishedQuestion

/-- Equation (5) with a nonnegative integral so infinite losses remain infinite. -/
def M {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X N : Ω → ℝ)
    (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal
    ((X ω - P[X | MeasurableSpace.comap (fun u => Real.sqrt s * X u + N u)
                      (borel ℝ)] ω)^2) ∂P

/-- The inputs may live on different spaces. Equality of distributions is
equality of their Borel probability measures. -/
def ConjectureOne : Prop :=
  ∀ (Ω Ξ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ)
    (P : Measure Ω) (Q : Measure Ξ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
    (X N : Ω → ℝ) (Y W : Ξ → ℝ),
    Measurable X → Measurable N → Measurable Y → Measurable W →
    Integrable X P → Integrable Y Q → (∫ ω, X ω ∂P) = 0 → (∫ ξ, Y ξ ∂Q) = 0 →
    P.map N = gaussianReal 0 1 → Q.map W = gaussianReal 0 1 →
    IndepFun X N P → IndepFun Y W Q →
    ((∀ s : ℝ, 0 ≤ s → M P X N s = M Q Y W s) ↔
      (P.map X = Q.map Y ∨ P.map X = Q.map (fun ξ => -Y ξ)))

end PublishedQuestion
