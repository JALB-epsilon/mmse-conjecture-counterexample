import UGSetup
import UFSetup

/-! # Central perturbations of a finite cloud -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

/-- The unnormalized mass given to the central site at parameter N. -/
def tiny (P : Cloud) (N : ℝ) := 2 * P.w 1 * Real.exp (-N)

/-- Data of the two perturbations of a fixed ordinary cloud. -/
structure Pattern (m : ℕ) (d : ℝ) where
  base : Cloud
  v : ℝ → ℝ
  left : ℝ → Cloud
  right : ℝ → Cloud
  radius : 1 ≤ d
  unit : base.total = 1
  spaced : base.Spaced 1
  pos : (1:ℝ) ∈ base.S
  neg : (-1:ℝ) ∈ base.S
  pair : base.w (-1) = base.w 1
  outside : ∀ u ∈ base.S, u = 1 ∨ u = -1 ∨ 2 ≤ |u|
  bound : ∀ u ∈ base.S, |u| ≤ d
  change : ∀ᶠ N : ℝ in atTop,
    (left N).S = insert 0 base.S ∧ (right N).S = base.S ∧
    (∀ u, (left N).w u = base.w u + if u = 0 then tiny base N else 0) ∧
    (∀ u, (right N).w u = base.w u + tiny base N * v u) ∧
    (left N).total = 1 + tiny base N ∧ (right N).total = 1 + tiny base N ∧
    (left N).Matched (right N) 0 d m

namespace Pattern
variable {m : ℕ} {d : ℝ}

def diff (p : Pattern m d) (N x : ℝ) :=
  (p.left N).profile x - (p.right N).profile x

def complexDiff (p : Pattern m d) (N : ℝ) (s : ℂ) :=
  (p.left N).B s - (p.right N).B s

def score (p : Pattern m d) (N : ℝ) (ζ : ℂ) :=
  ∫ x : ℝ, Complex.exp (-Complex.I * ζ * x) * (p.diff N x : ℂ)

end Pattern

end Inverse

end MMSE
