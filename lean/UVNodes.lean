import UGSetup
import Mathlib.Algebra.Group.ForwardDiff

/-! # Moment cancellation by a signed lattice perturbation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace LatticeCloud

variable {P Q : Cloud} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}


def node (j : ℕ) : ℝ := -1 + j
def nodes (m : ℕ) : Finset ℝ := (Finset.range (m+1)).image node

lemma node_inj : Function.Injective node := by
  intro j k h
  exact Nat.cast_injective (R:=ℝ) (add_left_cancel h)

lemma nodes_mem (hj : j ≤ m) : node j ∈ nodes m :=
  Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩

lemma mem_nodes (h : x ∈ nodes m) : ∃ j ≤ m, node j = x := by
  obtain ⟨j,hj,hh⟩ := Finset.mem_image.mp h
  exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),hh⟩

lemma nodes_card (m : ℕ) : (nodes m).card = m+1 := by
  rw [nodes, Finset.card_image_of_injective _ node_inj,Finset.card_range]

lemma nodes_zero (hm : 1 ≤ m) : 0 ∈ nodes m := by
  simpa [node] using nodes_mem hm

lemma nodes_one (hm : 2 ≤ m) : 1 ∈ nodes m := by
  have h := nodes_mem hm
  norm_num [node] at h
  exact h

lemma nodes_neg (m : ℕ) : -1 ∈ nodes m := by
  simpa [node] using nodes_mem (Nat.zero_le m)

lemma nodes_bound (hx : x ∈ nodes m) : |x| ≤ (m:ℝ)+1 := by
  obtain ⟨j,hj,rfl⟩ := mem_nodes hx
  have h : (j:ℝ) ≤ (m:ℝ) := by exact_mod_cast hj
  rw [node,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma nodes_gap (hx : x ∈ nodes m) (hy : y ∈ nodes m) (hne : x ≠ y) :
    1 ≤ |x-y| := by
  obtain ⟨j,_,rfl⟩ := mem_nodes hx
  obtain ⟨k,_,rfl⟩ := mem_nodes hy
  have hj : j ≠ k := fun h => hne (congrArg node h)
  rw [node,node]
  rcases lt_or_gt_of_ne hj with h|h
  · have h' : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
    linarith [neg_le_abs ((-1+j:ℝ)-(-1+k))]
  have h' : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
  linarith [le_abs_self ((-1+j:ℝ)-(-1+k))]

/-- The coefficients of the order m forward difference starting at minus one. -/
def delta (m : ℕ) (x : ℝ) : ℝ :=
  if x ∈ nodes m then (-1:ℝ)^(m - ⌊x+1⌋₊) * m.choose ⌊x+1⌋₊ else 0

lemma delta_at (hj : j ≤ m) :
    delta m (node j) = (-1:ℝ)^(m-j) * m.choose j := by
  rw [delta, if_pos (nodes_mem hj), show node j + 1 = (j:ℝ) by unfold node; ring,
    Nat.floor_natCast]

lemma delta_last (m : ℕ) : delta m (node m) = 1 := by
  simp [delta_at (le_refl m)]

lemma delta_ne (hm : 1 ≤ m) : delta m 0 ≠ 0 := by
  have h := delta_at hm
  simp [node] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) (by exact_mod_cast (by omega : m ≠ 0))

lemma delta_moment (hk : k < m) : ∑ x ∈ nodes m, delta m x * x^k = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R:=ℝ) hk) (-1)
  rw [fwdDiff_iter_eq_sum_shift,Pi.zero_apply] at h
  rw [nodes,Finset.sum_image node_inj.injOn,← h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [delta_at (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  simp [zsmul_eq_mul,node]

lemma moment_nodes (h : P.S ⊆ nodes m) (k : ℕ) :
    P.moment k = ∑ x ∈ nodes m, P.w x * x^k := by
  refine Finset.sum_subset h fun x _ hx => ?_
  rw [P.off x hx,zero_mul]

lemma delta_matched (hP : P.S ⊆ nodes m) (hQ : Q.S ⊆ nodes m)
    (h : ∀ x, P.w x - Q.w x = τ * delta m x) : P.Matched Q 0 (m+1) m := by
  refine ⟨fun x hx => by rw [sub_zero]; exact nodes_bound (hP hx),
    fun x hx => by rw [sub_zero]; exact nodes_bound (hQ hx),fun k hk => ?_⟩
  rw [moment_nodes hP,moment_nodes hQ,← sub_eq_zero,← Finset.sum_sub_distrib]
  simp_rw [← sub_mul,h,mul_assoc]
  rw [← Finset.mul_sum,delta_moment hk,mul_zero]

lemma total_matched (hm : 1 ≤ m) (h : P.Matched Q 0 d m) : P.total = Q.total := by
  simpa [Cloud.total,Cloud.moment] using h.moments 0 hm


end LatticeCloud

end Inverse

end MMSE
