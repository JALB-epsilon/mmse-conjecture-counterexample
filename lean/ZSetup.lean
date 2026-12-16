import MPolynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Centered finite inputs and the complex Gaussian transform -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

/-- Coordinates are centered at the midpoint of the extreme sites. -/
structure Model where
  S : Finset ℝ
  p : ℝ → ℝ
  R : ℝ
  pos : 0 < R
  left : -R ∈ S
  right : R ∈ S
  bound : ∀ x ∈ S, |x| ≤ R
  mass_pos : ∀ x ∈ S, 0 < p x
  outside : ∀ x, x ∉ S → p x = 0
  total : ∑ x ∈ S, p x = 1

namespace Model

def tilt (A : Model) (s z : ℂ) (x : ℝ) :=
  (A.p x : ℂ) * Complex.exp ((x:ℂ)*z - s*(x:ℂ)^2/2)

def moment (A : Model) (k : ℕ) (s z : ℂ) :=
  ∑ x ∈ A.S, A.tilt s z x * (x:ℂ)^k

def cost (A : Model) (s z : ℂ) :=
  A.moment 2 s z - (A.moment 1 s z)^2 / A.moment 0 s z

def sym (A : Model) (s z : ℂ) := A.cost s z + A.cost s (-z)

def same (A B : Model) := (∀ x, A.p x = B.p x) ∨ (∀ x, A.p x = B.p (-x))

end Model

def error (A B : Model) (s z : ℂ) := A.sym s z - B.sym s z

def gauss (s z : ℂ) := Complex.exp (-(z^2)/(2*s))

def Flat (l : Filter ℝ) (F : ℂ → ℂ → ℂ) :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ n : ℕ,
    Tendsto (fun s : ℝ => (∫ t : ℝ in -r..r, gauss s t * F s t) / (s:ℂ)^n) l (𝓝 0)

def Vanish (F : ℂ → ℂ → ℂ) (s c : ℂ) (R : ℝ) :=
  (∮ z in C(c,R), gauss s z * F s z) = 0

end Low

end MMSE
