import UGRows
import UFSetup

/-! # Growth and moment bounds at successive stages -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}

open CloudLimit

variable {M ε : ℝ}

/-- Reserve mass and second moment for all future steps, and retain the distinguished atom. -/
structure Safe (M x ε L : ℝ) (P Q : Cloud) : Prop where
  mass : P.total + reserve L ≤ 2
  secondP : P.moment 2 + reserve L ≤ M
  secondQ : Q.moment 2 + reserve L ≤ M
  big : 1/4 ≤ P.w x
  gap : ∀ y, Q.w y + ε ≤ P.w x

structure State (m : ℕ) (M x ε L : ℝ) (P Q : Cloud) : Prop where
  ready : Prepared m L P Q
  safe : Safe M x ε L P Q
  small : Small (P.profile - Q.profile) (Real.exp (-L))

lemma attach_extends (P : Cloud) (h : Batch m d L A B w t) :
    P.Extends (attach P h) := combine_extends (row P h) none

lemma attach_reserved (hL : 1000 ≤ L) (hm : P.total + reserve L ≤ 2)
    (h : Batch m d L A B w t) :
    (attach P h).total + reserve (1000*L) ≤ 2 := by
  have hb : (∑ i, |w i|) ≤ allowance L := h.budget
  rw [attach_total]
  linarith only [hm,hb,mass_reserve hL]

lemma attach_second (hL : 1000 ≤ L) (h : Batch m d L A B w t)
    (hr : ∀ i, ∀ z ∈ (row P h i).S, |z-site L i| ≤ radius L)
    (hm : P.moment 2 + reserve L ≤ M) :
    (attach P h).moment 2 + reserve (1000*L) ≤ M := by
  have hs : (∑ i : Fin n, (row P h (some i)).moment 2) ≤
      allowance L * Real.exp (L/3)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.budget (sq_nonneg _))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hg := square_le (row P h (some i)) (groups_bound hL h.card hr (some i))
    rwa [row_mass] at hg
  rw [attach,combine_moment,Fintype.sum_option,row]
  linarith only [hm,hs,allowance_reserve hL]

lemma preserve_gap (hL : 1000 ≤ L) (he : ε ≤ 1/8) (hs : Safe M x ε L P Q)
    (h : Batch m d L A B w t) (sep : Separate (row Q (swap_batch h)) (distance L))
    (y : ℝ) : (attach Q (swap_batch h)).w y + ε ≤ (attach P h).w x := by
  have hd : 0 < distance L := Real.exp_pos _
  refine le_trans ?_ (attach_extends P h x)
  by_cases hy : y ∈ (attach Q (swap_batch h)).S
  · obtain ⟨j,hj⟩ := combine_mem.mp hy
    rw [attach,combine_weight sep hd hj]
    cases j with
    | none => exact hs.gap y
    | some i =>
      have hi := stage_bound (row Q (swap_batch h) (some i)) y
      rw [row_mass] at hi
      linarith only [hi,he,hs.big,weight_bound h i,allowance_small hL]
  rw [(attach Q (swap_batch h)).off y hy]
  linarith only [he,hs.big]

lemma attach_safe (hL : 1000 ≤ L) (hd : d ≤ Real.exp (L/100)) (he : ε ≤ 1/8)
    (hp : Prepared m L P Q) (hs : Safe M x ε L P Q) (h : Batch m d L A B w t) :
    Safe M x ε (1000*L) (attach P h) (attach Q (swap_batch h)) := by
  have hm := row_matched hL hd hp h
  exact ⟨attach_reserved hL hs.mass h,
    attach_second hL h (fun i => (hm i).left) hs.secondP,
    attach_second hL (swap_batch h) (fun i => (hm i).right) hs.secondQ,
    hs.big.trans (attach_extends P h x),
    preserve_gap hL he hs h (groups_separate hL (fun i => (hm i).right))⟩

lemma attach_ready (hL : 1000 ≤ L) (hd : d ≤ Real.exp (L/100))
    (hp : Prepared m L P Q) (hmass : P.total + reserve L ≤ 2)
    (h : Batch m d L A B w t) :
    Prepared m (1000*L) (attach P h) (attach Q (swap_batch h)) := by
  have ht : (attach P h).total = (attach Q (swap_batch h)).total := by
    rw [attach_total,attach_total,hp.equal]
  have hl : 1 ≤ (attach P h).total := by
    rw [attach_total]
    exact hp.lower.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hu : (attach P h).total ≤ 2 := by
    have hv : 0 < reserve (1000*L) := Real.exp_pos _
    linarith only [hv,attach_reserved hL hmass h]
  have hm := row_matched hL hd hp h
  have hR : Real.exp (-L/3) ≤ distance L := Real.exp_le_exp.mpr (by linarith)
  have hh (i : Option (Fin n)) := (hm i).left
  have hk (i : Option (Fin n)) := (hm i).right
  refine ⟨ht,hl,?_,?_,?_,?_,?_⟩
  · rw [show 5*(1000*L) = 5000*L by ring]
    exact combine_controlled (row_controlled hL hp.left h) hu
  · rw [show 5*(1000*L) = 5000*L by ring]
    exact combine_controlled (row_controlled hL hp.right (swap_batch h)) (ht.symm.trans_le hu)
  · rw [show -(1000*L)/3000 = -L/3 by ring]
    exact combine_spaced (row_spaced hL hp.spaceP h) hR (groups_separate hL hh)
  · rw [show -(1000*L)/3000 = -L/3 by ring]
    exact combine_spaced (row_spaced hL hp.spaceQ (swap_batch h)) hR (groups_separate hL hk)
  rw [show 1000*L/3000 = L/3 by ring]
  refine ⟨?_,?_,combine_match (site L) hm⟩
  · intro x hx
    obtain ⟨i,hi⟩ := combine_mem.mp hx
    rw [sub_zero]
    exact groups_bound hL h.card hh i x hi
  intro x hx
  obtain ⟨i,hi⟩ := combine_mem.mp hx
  rw [sub_zero]
  exact groups_bound hL h.card hk i x hi

end Placement

end Inverse

end MMSE
