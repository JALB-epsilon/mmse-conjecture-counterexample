import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Scalar Gaussian estimation as a question about laws

This file imports only Mathlib. It can be read before any MMSE proof.
Guo, Wu, Shamai and Verdú, equations (3)–(5) and Conjecture 1,
https://arxiv.org/pdf/1004.3332#page=19.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SourceClaim

/-- Every Borel estimator is allowed. The input and noise have the product law.
An estimator with infinite risk contributes infinity. -/
def errors (μ : Measure ℝ) (s : ℝ) : Set ℝ≥0∞ :=
  {e | ∃ g : ℝ → ℝ, Measurable g ∧
     e = ∫⁻ w : ℝ × ℝ, ENNReal.ofReal ((w.1 - g (Real.sqrt s * w.1 + w.2))^2)
       ∂(μ.prod (gaussianReal 0 1))}

/-- Minimum mean-square error defined from the decision problem. -/
def optimum (μ : Measure ℝ) (s : ℝ) : ℝ≥0∞ := sInf (errors μ s)

/-- A finite first moment makes the zero-mean assumption meaningful. -/
def centered (μ : Measure ℝ) : Prop :=
  Integrable (fun x : ℝ => x) μ ∧ (∫ x, x ∂μ) = 0

/-- The law-level statement, with all nonnegative real signal levels.
No second moment, alphabet or regularity assumption is imposed here. -/
def Conjecture1 : Prop :=
  ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    centered μ → centered ν →
    ((∀ s : ℝ, 0 ≤ s → optimum μ s = optimum ν s) ↔
      (μ = ν ∨ μ = ν.map (fun x => -x)))

/-- The conditional-expectation loss in equation (5), in any realization. -/
def loss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X N : Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  (X ω - MeasureTheory.condExp
    (MeasurableSpace.comap (fun u => Real.sqrt s * X u + N u) (borel ℝ)) P X ω)^2

end SourceClaim
