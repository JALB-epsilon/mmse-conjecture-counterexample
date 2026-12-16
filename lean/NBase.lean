import ZSetup
import VABase

/-! # Gaussian integral representations with uniform complex neighborhoods -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

/-- A likelihood representation prior to Gaussian integration. -/
structure Representation (μ : Measure ℝ) where
  Q : ℂ → ℂ → ℂ
  formula : ∀ s : ℝ, 0 < s →
    (∫ z : ℝ, Low.gauss s z * Q s z) = ((√(2*π*s) * mmse μ s : ℝ) : ℂ)
  control : ∀ a : ℝ, 0 ≤ a → ∃ d C B : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ B ∧ 2*a*B < 1 ∧
    ∀ s : ℂ, ‖s-a‖ ≤ d → ∀ z : ℝ, AnalyticAt ℂ (Function.uncurry Q) (s,z) ∧
      ‖Q s z‖ ≤ C * Real.exp (B*z^2)

/-- Positive weights. The sites and variances may repeat, and zero variance
gives an atom. -/
structure Mix (n : ℕ) where
  w : Fin n → ℝ
  x : Fin n → ℝ
  b : Fin n → ℝ≥0
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1

def Mix.law {n : ℕ} (A : Mix n) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (A.w i) • gaussianReal (A.x i) (A.b i)

end SamplingLaw

end MMSE
