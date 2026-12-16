import UVNodes

/-! # Small perturbations preserving a prescribed finite support -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace LatticeCloud

variable {P Q : Cloud} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}


/-- A perturbation vanishes away from the chosen sites. -/
def Located (P : Cloud) (v : ℝ → ℝ) : Prop := ∀ x, x ∉ P.S → v x = 0

def magnitude (P : Cloud) (v : ℝ → ℝ) : ℝ := 1 + ∑ x ∈ P.S, |v x|

lemma magnitude_pos (P : Cloud) (v : ℝ → ℝ) : 0 < magnitude P v :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma le_magnitude (v : ℝ → ℝ) (hx : x ∈ P.S) : |v x| ≤ magnitude P v := by
  refine le_trans (Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _) hx) ?_
  exact le_add_of_nonneg_left zero_le_one

lemma small_exists (P : Cloud) (v : ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/8 ∧ τ * magnitude P v ≤ a ∧ τ * magnitude P v ≤ b := by
  have hm := magnitude_pos P v
  let τ := min (1/8) (min a b / magnitude P v)
  have ht : τ * magnitude P v ≤ min a b := (le_div_iff₀ hm).mp (min_le_right _ _)
  exact ⟨τ,by unfold τ; positivity,min_le_left _ _,ht.trans (min_le_left _ _),
    ht.trans (min_le_right _ _)⟩

def adjust (P : Cloud) (v : ℝ → ℝ) (τ : ℝ) : Cloud := by
  classical
  exact if h : ∀ x ∈ P.S, 0 < P.w x + τ*v x then
    ⟨P.S,fun x => if x ∈ P.S then P.w x + τ*v x else 0,P.nonempty,
      fun x hx => by simpa only [if_pos hx] using h x hx, fun _ hx => if_neg hx⟩
  else P

lemma adjust_sites (P : Cloud) (v : ℝ → ℝ) (τ : ℝ) : (adjust P v τ).S = P.S := by
  unfold adjust
  split <;> rfl

structure Adjusts (P : Cloud) (v : ℝ → ℝ) (τ a : ℝ) : Prop where
  weight : ∀ x, (adjust P v τ).w x = P.w x + τ*v x
  floor : ∀ x ∈ P.S, a/2 ≤ (adjust P v τ).w x
  variation : (adjust P v τ).variation P ≤ τ * magnitude P v

lemma adjusts (hv : Located P v) (ha : 0 < a) (hf : ∀ x ∈ P.S, a ≤ P.w x)
    (ht : 0 < τ) (hs : τ * magnitude P v ≤ a/2) : Adjusts P v τ a := by
  have hl (x : ℝ) (hx : x ∈ P.S) : a/2 ≤ P.w x + τ*v x := by
    have hu : |τ*v x| ≤ a/2 := by
      rw [abs_mul,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (le_magnitude v hx) ht.le).trans hs
    linarith only [(abs_le.mp hu).1,hf x hx]
  have h (x : ℝ) (hx : x ∈ P.S) : 0 < P.w x + τ*v x :=
    lt_of_lt_of_le (half_pos ha) (hl x hx)
  have hw (x : ℝ) : (adjust P v τ).w x = P.w x + τ*v x := by
    by_cases hx : x ∈ P.S
    · rw [adjust,dif_pos h]
      exact if_pos hx
    rw [(adjust P v τ).off x (by rwa [adjust_sites]),P.off x hx,hv x hx,mul_zero,add_zero]
  refine ⟨hw,fun x hx => (hl x hx).trans_eq (hw x).symm,?_⟩
  rw [Cloud.variation,adjust_sites,Finset.union_idempotent]
  simp_rw [hw,add_sub_cancel_left,abs_mul,abs_of_pos ht]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht.le


end LatticeCloud

end Inverse

end MMSE
