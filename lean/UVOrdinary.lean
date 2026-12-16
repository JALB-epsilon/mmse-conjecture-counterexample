import UVAdjust
import UPSetup

/-! # An ordinary cloud on a lattice with the central site removed -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace LatticeCloud

variable {P Q : Cloud} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}


def ordinarySites (m : ℕ) : Finset ℝ := (nodes m).erase 0

lemma ordinary_neg (m : ℕ) : -1 ∈ ordinarySites m :=
  Finset.mem_erase.mpr ⟨by norm_num,nodes_neg m⟩

lemma ordinary_pos (hm : 2 ≤ m) : 1 ∈ ordinarySites m :=
  Finset.mem_erase.mpr ⟨one_ne_zero,nodes_one hm⟩

lemma ordinary_not_zero (m : ℕ) : (0:ℝ) ∉ ordinarySites m := Finset.notMem_erase _ _

lemma ordinary_mem (h : x ∈ ordinarySites m) : x ∈ nodes m := Finset.mem_of_mem_erase h

lemma ordinary_outside (h : x ∈ ordinarySites m) :
    x = 1 ∨ x = -1 ∨ 2 ≤ |x| := by
  obtain ⟨hn,hx⟩ := Finset.mem_erase.mp h
  obtain ⟨j,_,rfl⟩ := mem_nodes hx
  rcases le_or_gt j 2 with hj|hj
  · interval_cases j <;> norm_num [node] at hn ⊢
    · exact (hn rfl).elim
    · exact Or.inl rfl
  have h3 : (3:ℝ) ≤ j := by exact_mod_cast hj
  right
  right
  unfold node
  linarith only [h3,le_abs_self (-1+(j:ℝ))]

def unitWeight (m : ℕ) : ℝ := ((ordinarySites m).card:ℝ)⁻¹

lemma unitWeight_pos (m : ℕ) : 0 < unitWeight m := by
  have h : 0 < (ordinarySites m).card := Finset.card_pos.mpr ⟨_,ordinary_neg m⟩
  unfold unitWeight
  positivity

def ordinary (m : ℕ) : Cloud where
  S := ordinarySites m
  w := fun x => if x ∈ ordinarySites m then unitWeight m else 0
  nonempty := ⟨_,ordinary_neg m⟩
  pos := by
    intro x hx
    rw [if_pos hx]
    exact unitWeight_pos m
  off := fun _ hx => if_neg hx

lemma ordinary_weight (hx : x ∈ (ordinary m).S) : (ordinary m).w x = unitWeight m :=
  if_pos hx

lemma ordinary_total (m : ℕ) : (ordinary m).total = 1 := by
  have h : (ordinary m).total = ∑ _x ∈ (ordinary m).S, unitWeight m :=
    Finset.sum_congr rfl (fun _ hx => ordinary_weight hx)
  rw [h,Finset.sum_const,nsmul_eq_mul]
  have hp : 0 < ((ordinarySites m).card:ℝ) := inv_pos.mp (unitWeight_pos m)
  exact mul_inv_cancel₀ hp.ne'

lemma ordinary_spaced (m : ℕ) : (ordinary m).Spaced 1 :=
  fun _ hx _ hy hn => nodes_gap (ordinary_mem hx) (ordinary_mem hy) hn

lemma tiny_pos (hm : 2 ≤ m) (N : ℝ) : 0 < tiny (ordinary m) N := by
  unfold tiny
  exact mul_pos (mul_pos (by norm_num) ((ordinary m).pos _ (ordinary_pos hm))) (Real.exp_pos _)

def withCenter (hm : 2 ≤ m) (N : ℝ) : Cloud where
  S := insert 0 (ordinary m).S
  w := fun x => (ordinary m).w x + if x = 0 then tiny (ordinary m) N else 0
  nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  pos := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h|h
    · rw [h,if_pos rfl,(ordinary m).off 0 (ordinary_not_zero m),zero_add]
      exact tiny_pos hm N
    rw [if_neg (Finset.mem_erase.mp h).1,add_zero]
    exact (ordinary m).pos x h
  off := by
    intro x hx
    obtain ⟨hn,h⟩ := not_or.mp (mt Finset.mem_insert.mpr hx)
    rw [(ordinary m).off x h,if_neg hn,add_zero]

lemma center_sites (hm : 2 ≤ m) (N : ℝ) : (withCenter hm N).S = nodes m :=
  Finset.insert_erase (nodes_zero (by omega))

lemma center_total (hm : 2 ≤ m) (N : ℝ) :
    (withCenter hm N).total = 1 + tiny (ordinary m) N := by
  rw [Cloud.total]
  change (∑ x ∈ insert (0:ℝ) (ordinary m).S, (withCenter hm N).w x) = _
  have hn : (0:ℝ) ∉ (ordinary m).S := ordinary_not_zero m
  rw [Finset.sum_insert hn]
  have hs : ∑ x ∈ (ordinary m).S, (withCenter hm N).w x = (ordinary m).total := by
    refine Finset.sum_congr rfl fun x hx => ?_
    change (ordinary m).w x + (if x = 0 then tiny (ordinary m) N else 0) = _
    rw [if_neg (Finset.mem_erase.mp hx).1,add_zero]
  rw [hs,ordinary_total]
  change (ordinary m).w 0 + (if (0:ℝ) = 0 then tiny (ordinary m) N else 0) + 1 = _
  rw [(ordinary m).off 0 hn,if_pos rfl,zero_add,add_comm]


end LatticeCloud

end Inverse

end MMSE
