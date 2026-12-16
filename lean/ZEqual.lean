import ZOutside

/-! # Cancellations at symmetric endpoints have different pole orders -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {S : Set ℂ} {a b c d t L : ℝ} {i k n : ℕ}
  {f g h : ℝ → ℂ → ℂ} {u v w : ℂ → ℂ} {z : ℂ}
  {X Y U V : Track} {P Q J K : TraceRow} {A B : Model}


lemma empty_row : EntireRow (0 : TraceRow) := fun _ => differentiable_const _

lemma tracks_empty (S : Set ℂ) (a : ℝ) : Tracks S a (0 : Track) (0 : TraceRow) := by
  intro k
  simpa using Rapid.const S 0

namespace Model

def completion (A B : Model) : Track := B.data+B.mirror.data-A.data

lemma even_limit (hs : IsCompact S) (he : A.SameEnds B) (d : ℝ) :
    ∃ (c : ℝ) (W : TraceRow), EntireRow W ∧ (c < d → W A.root 0 ≠ 0) ∧
      Tracks S c (A.mirror.data - A.completion B) W := by
  have hid : A.mirror.data - A.completion B =
      A.data+A.mirror.data-(B.data+B.mirror.data) := by
    unfold completion
    abel
  rw [hid]
  by_cases h : ∀ x, A.p x + A.p (-x) = B.p x + B.p (-x)
  · rw [even_data he h,sub_self]
    exact ⟨d,0,empty_row,fun ht => (lt_irrefl _ ht).elim,tracks_empty _ _⟩
  obtain ⟨c,W,_,hw,h0,h1⟩ := even_shell hs he h
  exact ⟨c,W,hw,fun _ => h0,h1⟩

lemma different_orders (hv : A.Valid S) (hp : A.p (-A.R) = A.p A.R)
    (hu : EntireRow P) (hx : EntireRow Q) (hw : EntireRow K)
    (h1 : P A.root 0 ≠ 0) (h2 : Q A.root 0 ≠ 0) (h3 : c < d → K A.root 0 ≠ 0) :
    Pole S A.root (fun z =>
      (if min d c = d then secondLoss (A.edge z) (P z) (Q z) else 0) +
      (if min d c = c then firstLoss (A.edge z) (K z) else 0)) := by
  rcases lt_trichotomy c d with h|h|h
  · simp only [min_eq_right h.le,if_neg h.ne,if_true,zero_add]
    exact symmetric_pole hv hp hw (h3 h)
  · subst c
    simp only [min_self,if_true]
    exact mixed_pole hv hp hu hx hw h1 h2
  · simp only [min_eq_left h.le,if_neg h.ne,if_true,add_zero]
    have hz : ∀ z, firstLoss (A.edge z) ((0:TraceRow) z) = 0 := by
      intro z
      simp [firstLoss]
    simpa only [hz,add_zero] using mixed_pole hv hp hu hx empty_row h1 h2

theorem same_at_equal_ends (hs : IsCompact S) (ha : A.Valid S) (he : A.SameEnds B)
    (hh : Detects S A.root (error A B)) (hp : A.p (-A.R) = A.p A.R) :
    A.same B := by
  by_contra h
  obtain ⟨a,U,_,hu,hu0,hu1⟩ := diff_shell hs he (fun hn => h (.inl hn))
  obtain ⟨b,V,_,hv,hv0,hv1⟩ := diff_shell hs (he.again hp) (fun hn => h (.inr hn))
  obtain ⟨c,W,hw,hw0,hw1⟩ := even_limit hs he (a+b)
  have hA := A.data_limit hs
  have hA' : Tracks S 0 A.mirror.data A.edge :=
    PoleWork.equal_rows hp ▸ A.mirror.data_limit hs
  have hB : Tracks S 0 B.data A.edge := he.edge_eq ▸ B.data_limit hs
  have hB' : Tracks S 0 B.mirror.data A.edge := (he.again hp).edge_eq ▸ B.mirror.data_limit hs
  have hT : Tracks S 0 (A.completion B) A.edge := hB.residual hB' hA
  have hU : A.data-B.data = B.mirror.data - A.completion B := by unfold completion; abel
  have h1 := hA.mixed hB hB' hT hs ha.1 hU hu1 hv1
  have h2 := hA'.value_diff hT hs ha.1 hw1
  let f := fun t z => loss (A.data t z)+loss (A.completion B t z) -
    (loss (B.data t z)+loss (B.mirror.data t z))
  let g := fun t z => loss (A.mirror.data t z) - loss (A.completion B t z)
  have h3 := Rapid.mixed_sum (f:=f) (g:=g) h1 h2 hs (min_le_left _ _) (min_le_right _ _)
  apply hh.reject (a:=min (a+b) c + -(A.R^2/2)) _ (different_orders ha hp hu hv hw hu0 hv0 hw0)
  apply h3.change_path
  intro t z
  rw [←fac_mul,mul_assoc,←paired he.1,normRisk,normRisk]
  dsimp only [f,g]
  ring

theorem oriented (hs : IsCompact S) (ha : A.Valid S) (he : A.SameEnds B)
    (hh : Detects S A.root (error A B)) : A.same B := by
  by_cases hp : A.p (-A.R) = A.p A.R
  · exact same_at_equal_ends hs ha he hh hp
  exact .inl (outer_rules hs ha he hh hp)

end Model

end Low

end MMSE
