import UZCloud
import UZCut

/-! # Reindexing the retained terms as a real batch of normalized packets -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Assembly

open Complex (I)

variable {m n : ℕ} {d H L N x y r ω : ℝ} {p : Pattern m d} {f : ℝ → ℝ}

def index (S : Finset (Fin n)) (i : Fin S.card) : Fin n := S.equivFin.symm i

lemma index_mem (S : Finset (Fin n)) (i : Fin S.card) : index S i ∈ S :=
  (S.equivFin.symm i).property

lemma index_sum (S : Finset (Fin n)) (g : Fin n → ℝ) :
    ∑ i, g (index S i) = ∑ i ∈ S, g i := by
  refine (S.equivFin.symm.sum_comp (fun i => g i.val)).trans ?_
  rw [Finset.univ_eq_attach,Finset.sum_attach]

lemma budget (hL : 100 ≤ L) :
    2 * Real.exp (-(93/100)*L) ≤ Real.exp (-9*L/10) := by
  have h : 2 ≤ Real.exp (3*L/100) := by linarith only [Real.add_one_le_exp (3*L/100),hL]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

variable {N t : Fin n → ℝ} {w : Fin n → ℂ}

lemma retained_budget (hL : 100 ≤ L) (hN : ∀ i, mass p (N i) ≤ 2)
    (hw : (∑ i, ‖w i‖) ≤ Real.exp (-(93/100)*L)) (S : Finset (Fin n)) :
    (∑ i ∈ S, |coefficient p (N i) (w i)|) ≤ Real.exp (-9*L/10) := by
  refine (Finset.sum_le_sum (fun i _ => coefficient_bound (hN i) (w i))).trans ?_
  rw [← Finset.mul_sum]
  have h : (∑ i ∈ S, ‖w i‖) ≤ Real.exp (-(93/100)*L) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => norm_nonneg _)).trans hw
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans (budget hL)

lemma realize (hL : 100 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100))
    (hN : ∀ i, mass p (N i) ≤ 2)
    (hP : ∀ i, Packet m d L (first p (N i)) (second p (N i)))
    (ht : ∀ i, |t i| ≤ L/10)
    (hw : (∑ i, ‖w i‖) ≤ Real.exp (-(93/100)*L)) :
    ∃ (k : ℕ) (A B : Fin k → Cloud) (a y : Fin k → ℝ), Batch m d L A B a y ∧
      batchProfile A B a y = terms p N t w (kept L w) := by
  let S := kept L w
  let A (i : Fin S.card) := first p (N (index S i))
  let B (i : Fin S.card) := second p (N (index S i))
  let a (i : Fin S.card) := coefficient p (N (index S i)) (w (index S i))
  let y (i : Fin S.card) := t (index S i)
  refine ⟨_,A,B,a,y,⟨(count_le S).trans hn,?_,?_,fun i => ht _,fun i => hP _⟩,?_⟩
  · exact (index_sum S (fun i => |coefficient p (N i) (w i)|)).trans_le
      (retained_budget hL hN hw S)
  · intro i
    exact (kept_floor (index_mem S i)).trans (coefficient_floor _ _ _)
  funext x
  simp only [batchProfile,A,B,a,y,coefficient_profile]
  exact index_sum S (fun i => -(w i).re * p.diff (N i) (x-t i))

end Assembly

end Inverse

end MMSE
