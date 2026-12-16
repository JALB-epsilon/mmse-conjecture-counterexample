import ZSetup

/-! # Exponential approximation on the test circle and the extreme sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

abbrev Row := ℕ → ℂ
abbrev Track := ℝ → ℂ → Row
abbrev TraceRow := ℂ → Row

def fac (a t : ℝ) := (Real.exp (a*t) : ℂ)

def Rapid (S : Set ℂ) (f : ℝ → ℂ → ℂ) (g : ℂ → ℂ) :=
  ContinuousOn g S ∧ ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ z ∈ S,
    ‖f t z - g z‖ ≤ C * Real.exp (-b*t)

def Tracks (S : Set ℂ) (a : ℝ) (X : Track) (P : TraceRow) :=
  ∀ k : ℕ, Rapid S (fun t z => fac a t * X t z k) (fun z => P z k)

def EntireRow (P : TraceRow) := ∀ k : ℕ, Differentiable ℂ (fun z => P z k)

def loss (v : Row) := v 2 - (v 1)^2 / v 0

namespace Model

def data (A : Model) : Track :=
  fun t z k => fac (-(A.R^2/2)) t * A.moment k (-(t:ℂ)) z

def edge (A : Model) : TraceRow :=
  fun z k => A.tilt 0 z (-A.R) * (-(A.R:ℂ))^k + A.tilt 0 z A.R * (A.R:ℂ)^k

def root (A : Model) : ℂ :=
  ((Real.log (A.p (-A.R)/A.p A.R) : ℂ) + (π:ℂ)*Complex.I)/(2*(A.R:ℂ))

def mirror (A : Model) : Model where
  S := A.S.image Neg.neg
  p x := A.p (-x)
  R := A.R
  pos := A.pos
  left := Finset.mem_image.mpr ⟨_,A.right,rfl⟩
  right := Finset.mem_image.mpr ⟨_,A.left,neg_neg _⟩
  bound := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa only [abs_neg] using A.bound y hy
  mass_pos := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa using A.mass_pos y hy
  outside := by
    intro x hx
    exact A.outside _ (fun h => hx (Finset.mem_image.mpr ⟨_,h,neg_neg x⟩))
  total := by
    rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
    simpa using A.total

@[simp] lemma mirror_p (A : Model) (x : ℝ) : A.mirror.p x = A.p (-x) := rfl
@[simp] lemma mirror_R (A : Model) : A.mirror.R = A.R := rfl

def SameEnds (A B : Model) :=
  A.R = B.R ∧ A.p (-A.R) = B.p (-B.R) ∧ A.p A.R = B.p B.R

def Valid (A : Model) (S : Set ℂ) :=
  (∀ z ∈ S, A.edge z 0 ≠ 0) ∧ (∀ z ∈ S, A.mirror.edge z 0 ≠ 0)

end Model

def Detects (S : Set ℂ) (w : ℂ) (F : ℂ → ℂ → ℂ) :=
  ∀ (a : ℝ) (N D : ℂ → ℂ), Differentiable ℂ N → Differentiable ℂ D →
    (∀ z, D (-z) = D z) → D w = 0 → (∀ z ∈ S, D z ≠ 0) →
    Rapid S (fun t z => fac a t * F (-(t:ℂ)) z) (fun z => N z / D z) → N w = 0

def Pole (S : Set ℂ) (w : ℂ) (h : ℂ → ℂ) :=
  ∃ (N D : ℂ → ℂ), Differentiable ℂ N ∧ Differentiable ℂ D ∧ (∀ z, D (-z) = D z) ∧
    D w = 0 ∧ (∀ z ∈ S, D z ≠ 0) ∧ (∀ z ∈ S, h z = N z / D z) ∧ N w ≠ 0


def firstLoss (P U : Row) := U 2 - 2*(P 1/P 0)*U 1 + (P 1/P 0)^2*U 0

def secondLoss (P U V : Row) :=
  -2*(P 0*U 1-P 1*U 0)*(P 0*V 1-P 1*V 0)/(P 0)^3

def Model.outerLoss (A : Model) (z : ℂ) := loss (A.edge z)+loss (A.mirror.edge z)

end Low

end MMSE
