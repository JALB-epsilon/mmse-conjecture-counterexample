import VARegular
import VHIdentity

/-! # Entropy of a Gaussian smoothing and the standardized channel -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat

/-- Differential entropy after independent centered Gaussian noise of variance
t has been added. The parameter of interest is t > 0. -/
def entropy (μ : Measure ℝ) (t : ℝ) :=
  -∫ y, density μ t.toNNReal y * Real.log (density μ t.toNNReal y)

namespace Information

open Conditioning

/-- The residual at a trial input a for a sample (x,z). -/
def residual (s : ℝ) (p : ℝ × ℝ) (a : ℝ) := √s*p.1+p.2-√s*a

def logLoss (μ : Measure ℝ) (s : ℝ) (p : ℝ × ℝ) :=
  -Real.log (marginal μ s (√s*p.1+p.2))

/-- The entropy in the standardized channel √s X + Z. -/
def outputEntropy (μ : Measure ℝ) (s : ℝ) :=
  ∫ p, logLoss μ s p ∂μ.prod noise

/-- The numerator of the directional derivative of the negative log likelihood. -/
def direction (μ : Measure ℝ) (s x y : ℝ) :=
  ∫ a, K s a y * ((y-√s*a)*(x-a)) ∂μ

/-- The derivative evaluated at a given input and observation. -/
def slope (μ : Measure ℝ) (s : ℝ) (q : ℝ × ℝ) :=
  direction μ s q.1 q.2 / (2*√s*marginal μ s q.2)

end Information

end MMSE.Heat
