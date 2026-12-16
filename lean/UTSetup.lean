import UPSetup

/-! # Local inverse coefficients and Gaussian windows -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

/-- A holomorphic frequency window with uniform localization about a real center. -/
structure Window (L j : ℝ) (χ : ℂ → ℂ) : Prop where
  center : |j| ≤ 61000*L^2
  analytic : ∀ z, AnalyticAt ℂ χ z
  real : ∀ ω : ℝ, ‖χ ω‖ ≤ 1
  rect : ∀ z : ℂ, |z.im| ≤ 100000 → ‖χ z‖ ≤ Real.exp (2100*L)
  edge : ∀ z : ℂ, |z.im| ≤ 100000 → 199998 ≤ |z.re-j| →
    ‖χ z‖ ≤ Real.exp (-5800*L)

namespace Pattern

variable {k : ℕ} {d : ℝ}

/-- A coefficient of the local inverse of two packet scores. -/
structure LocalInverse (p : Pattern k d) (H L j N : ℝ) (a : ℂ → ℂ) : Prop where
  level : H ≤ N
  cap : N ≤ 500*L
  analytic : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 → AnalyticAt ℂ a z
  bound : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
    ‖a z‖ ≤ cost j * Real.exp (L/100)

end Pattern

end Inverse

end MMSE
