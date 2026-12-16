import AKContract

/-! # An exact root of the five coefficient equations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Witness

lemma mix_kernel (x : Fin 5 → ℝ) (h : ∀ i, mix x i = 0) (j : Fin 5) : x j = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp only [mix,U,Matrix.cons_val] at h0 h1 h2 h3 h4
  norm_num [zsmul_eq_mul] at h0 h1 h2 h3 h4
  fin_cases j <;> simp <;> linarith only [h0,h1,h2,h3,h4]

lemma apply_correction (x : Point) (i : Fin 5) :
    correction vars i x =
      mix (fun j => (multiplier j:ℤ) • Table.difference vars (j.val+3) x) i := by
  simp only [correction,mix,Pi.add_apply,Pi.smul_apply]

lemma multiplied_ne (i : Fin 5) : ((multiplier i:ℤ):ℝ) ≠ 0 := by
  have h := (scale_eq i).trans_gt (weight_pos 7)
  have hp : 0 < multiplier i := Nat.pos_of_mul_pos_right h
  exact_mod_cast hp.ne'

lemma positive {x : Point} (hx : x ∈ box) {i : Fin 5} (hi : (D:ℤ) ≤ V i) : 0 < x i := by
  have hp : (1:ℝ) ≤ point i := by
    rw [point,le_div_iff₀ (Nat.cast_pos.mpr D_pos),one_mul]
    exact_mod_cast hi
  have hv := (norm_le_pi_norm (x-point) i).trans (norm_point hx)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hv
  linarith only [hp,hv.1,radius_lt]

lemma right_eight {x : Point} (hx : x ∈ box) :
    -139 < Table.difference vars 8 x / weight 8 ∧
    Table.difference vars 8 x / weight 8 < -138 := by
  have hw : (0:ℝ) < weight 8 := Nat.cast_pos.mpr (weight_pos _)
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr R_pos
  have hl : -13899 * (weight 8:ℝ) < 100 * (Table.difference coord 8).center := by
    exact_mod_cast eighth.1
  have hu : 100 * ((Table.difference coord 8).center:ℝ) < -13801 * (weight 8:ℝ) := by
    exact_mod_cast eighth.2.1
  have hm : 200 * ((Table.difference coord 8).mag:ℝ) ≤ (weight 8:ℝ) * R := by
    exact_mod_cast eighth.2.2
  have h : 2*((Table.difference coord 8).mag:ℝ)*radius ≤ (weight 8:ℝ)/100 := by
    rw [radius,← div_eq_mul_inv,div_le_div_iff₀ hr (by norm_num)]
    linarith only [hm]
  have he := abs_le.mp (((valid_gap 8).offset hx).trans h)
  rw [lt_div_iff₀ hw,div_lt_iff₀ hw]
  constructor <;> linarith only [hl,hu,he.1,he.2]

theorem root :
    ∃ x : Point, 0 < x 1 ∧ 0 < x 3 ∧
      (∀ n, 3 ≤ n → n < 8 → Table.difference vars n x = 0) ∧
      -139 < Table.difference vars 8 x / weight 8 ∧
      Table.difference vars 8 x / weight 8 < -138 := by
  obtain ⟨x,hx,h⟩ := fixed
  refine ⟨x,positive hx point_positive.1,positive hx point_positive.2,?_,right_eight hx⟩
  intro n hn hn'
  let j : Fin 5 := ⟨n-3,by omega⟩
  have he := mix_kernel _ (fun i => (apply_correction x i).symm.trans (h i)) j
  rw [zsmul_eq_mul,show j.val+3 = n by dsimp [j]; omega] at he
  exact (mul_eq_zero.mp he).resolve_left (multiplied_ne j)


end Witness

end Three

end MMSE
