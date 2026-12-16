import UDSetup

/-! # Matched groups of finite positive measures -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Inverse.Cloud

/-- Total variation of the signed increment of a pair of clouds. -/
def variation (P Q : Cloud) : ℝ := ∑ u ∈ P.S ∪ Q.S, |P.w u - Q.w u|

/-- Moments up to order n-1 match within a common interval. -/
structure Matched (P Q : Cloud) (a d : ℝ) (n : ℕ) : Prop where
  left : ∀ u ∈ P.S, |u-a| ≤ d
  right : ∀ u ∈ Q.S, |u-a| ≤ d
  moments : ∀ k < n, P.moment k = Q.moment k

end MMSE.Inverse.Cloud
