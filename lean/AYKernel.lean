import AYContract

/-! # Invertibility of the integer preconditioner -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

namespace Certificate

set_option maxHeartbeats 2000000 in
lemma mix_kernel (x : Nine) (h : ∀ i, mix x i = 0) (j : Fin 9) : x j = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  simp only [mix,U,Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  norm_num [zsmul_eq_mul] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  fin_cases j <;> simp <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8]

lemma Contact.equation_zero {x : Nine} (h : Contact x) (i : Fin 9) :
    equations vars i x = 0 := by
  have hp := (scale_eq i).trans_gt (weight_pos 6)
  have hn : ((factor i:ℤ):ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hp).ne'
  have he := mix_kernel _ (fun j => (apply_correction x j).symm.trans (h.zero j)) i
  rw [zsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hn

end Certificate

end Sharp

end Three

end MMSE
