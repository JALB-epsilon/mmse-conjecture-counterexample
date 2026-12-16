import MBlockRisk
import MTransport

/-! # Finite positive measures for approximation in the Gaussian channel -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

/-- A finite, positive, possibly unnormalized collection of atoms. -/
structure Cloud where
  S : Finset ℝ
  w : ℝ → ℝ
  nonempty : S.Nonempty
  pos : ∀ x ∈ S, 0 < w x
  off : ∀ x, x ∉ S → w x = 0

namespace Cloud

def total (P : Cloud) := ∑ x ∈ P.S, P.w x

def moment (P : Cloud) (j : ℕ) := ∑ x ∈ P.S, P.w x * x^j

def value (P : Cloud) (s : ℝ) := blockMM P.S P.w s

def profile (P : Cloud) (x : ℝ) := Real.exp x * P.value (Real.exp x)

def Extends (P Q : Cloud) := ∀ x, P.w x ≤ Q.w x

end Cloud

def Counterexample :=
  ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
    (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν

end Inverse

end MMSE
