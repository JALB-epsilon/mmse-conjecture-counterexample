import UESetup

/-! # Finite synthesis data for separated clouds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

/-- Geometry of one pair before a cancellation step at parameter L. -/
structure Prepared (m : ℕ) (L : ℝ) (P Q : Cloud) : Prop where
  equal : P.total = Q.total
  lower : 1 ≤ P.total
  left : P.Controlled (5*L)
  right : Q.Controlled (5*L)
  spaceP : P.Spaced (Real.exp (-L/3000))
  spaceQ : Q.Spaced (Real.exp (-L/3000))
  matched : P.Matched Q 0 (Real.exp (L/3000)) m

/-- Geometry of a normalized packet before the output translation and rescaling. -/
structure Packet (m : ℕ) (d L : ℝ) (A B : Cloud) : Prop where
  massA : A.total = 1
  massB : B.total = 1
  left : A.Controlled (1000*L)
  right : B.Controlled (1000*L)
  spaceA : A.Spaced 1
  spaceB : B.Spaced 1
  matched : A.Matched B 0 d m

/-- Coefficient, shift, and cardinality bounds for finite synthesis. -/
structure Batch (m : ℕ) (d L : ℝ) {n : ℕ} (A B : Fin n → Cloud)
    (w y : Fin n → ℝ) : Prop where
  card : (n:ℝ) ≤ Real.exp (L/100)
  budget : ∑ i, |w i| ≤ Real.exp (-9*L/10)
  floor : ∀ i, Real.exp (-2000*L) ≤ |w i|
  shift : ∀ i, |y i| ≤ L/10
  packet : ∀ i, Packet m d L (A i) (B i)

def batchProfile {n : ℕ} (A B : Fin n → Cloud) (w y : Fin n → ℝ) (x : ℝ) :=
  ∑ i, w i * ((A i).profile (x-y i) - (B i).profile (x-y i))

/-- The approximation furnished by the inverse multipliers. -/
def Synthesis (small : (ℝ → ℝ) → ℝ → Prop) (m : ℕ) (d : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared m L P Q →
    small (P.profile - Q.profile) (Real.exp (-L)) →
    ∃ (n : ℕ) (A B : Fin n → Cloud) (w y : Fin n → ℝ), Batch m d L A B w y ∧
      small (P.profile - Q.profile + batchProfile A B w y) (Real.exp (-1500*L))

/-- Real-axis bound obtained from Fourier inversion. -/
def Inversion (small : (ℝ → ℝ) → ℝ → Prop) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ (P Q : Cloud) (b : ℝ), small (P.profile - Q.profile) b →
    ∀ x, |P.profile x - Q.profile x| ≤ K*b

/-- Horizontal contour shifts with an integrable pointwise bound in the log variable. -/
def SectorConversion (small : (ℝ → ℝ) → ℝ → Prop) : Prop :=
  ∀ᶠ A : ℝ in atTop, ∀ (F : ℂ → ℂ) (f : ℝ → ℝ) (b : ℝ), 0 ≤ b →
    (∀ s, Sector A s → AnalyticAt ℂ F s) →
    (∀ x : ℝ, F ↑(Real.exp x) = ↑(f x)) →
    (∀ s, Sector A s → ‖F s‖ ≤ b * min ‖s‖ ‖s‖⁻¹) →
    small f (b * Real.exp (3*A))

end Inverse

end MMSE
