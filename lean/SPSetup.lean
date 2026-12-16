import HFinite

/-! # Finite-channel evaluation in site coordinates -/
noncomputable section
open MeasureTheory
open scoped Real
namespace MMSE.Sampling

variable {ι : Type*} [Fintype ι]

/-- Integrated Gaussian risk with explicit site weights and locations. -/
def eval (w x : ι → ℝ) (s : ℝ) : ℝ :=
  ∫ y : ℝ, (∑ i, w i * K s (x i) y * (x i)^2) -
    (∑ i, w i * K s (x i) y * x i)^2 / (∑ i, w i * K s (x i) y)

end MMSE.Sampling
