import AYIdentify

/-! # Strict bounds for the sites, weights and leading discrepancy -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

namespace Certificate

variable {x : Nine}

lemma approx_bound (h : Contact x) (i : Fin 9) :
    (approx i:ℝ) - 2 ≤ 1000*x i ∧ 1000*x i ≤ (approx i:ℝ) + 2 := by
  have h₁ : ((approx i:ℝ)-1)*D ≤ 1000*V i := by exact_mod_cast (point_estimate i).1
  have h₂ : 1000*(V i:ℝ) ≤ ((approx i:ℝ)+1)*D := by exact_mod_cast (point_estimate i).2
  have hp : (approx i:ℝ)-1 ≤ 1000*point i ∧ 1000*point i ≤ (approx i:ℝ)+1 := by
    rw [point,← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr D_pos),div_le_iff₀ (Nat.cast_pos.mpr D_pos)]
    exact ⟨h₁,h₂⟩
  have hr : radius < (1:ℝ)/1000 := by
    rw [radius,← one_div,div_lt_div_iff₀ (Nat.cast_pos.mpr R_pos) (by norm_num),one_mul,one_mul]
    exact_mod_cast (by decide +kernel : 1000 < R)
  have hv := (norm_le_pi_norm (x-point) i).trans (norm_point h.mem)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hv
  constructor <;> linarith only [hp.1,hp.2,hv.1,hv.2,hr]

lemma Contact.positions (h : Contact x) :
    0 < x 0 ∧ 0 < x 1 ∧ 0 < x 3 ∧ x 5 < x 6 ∧ x 7 < x 8 ∧
    x 6-x 5 < other (left9 x) (x 5) (x 6)-x 6 ∧
    x 8-x 7 < other (right9 x) (x 7) (x 8)-x 8 := by
  have h0 := approx_bound h 0
  have h1 := approx_bound h 1
  have h2 := approx_bound h 2
  have h3 := approx_bound h 3
  have h4 := approx_bound h 4
  have h5 := approx_bound h 5
  have h6 := approx_bound h 6
  have h7 := approx_bound h 7
  have h8 := approx_bound h 8
  simp only [approx,Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
  change (145:ℝ) ≤ (1000:ℝ)*x 0 ∧ (1000:ℝ)*x 0 ≤ (149:ℝ) at h0
  change (2226:ℝ) ≤ (1000:ℝ)*x 1 ∧ (1000:ℝ)*x 1 ≤ (2230:ℝ) at h1
  change (1540:ℝ) ≤ (1000:ℝ)*x 2 ∧ (1000:ℝ)*x 2 ≤ (1544:ℝ) at h2
  change (1725:ℝ) ≤ (1000:ℝ)*x 3 ∧ (1000:ℝ)*x 3 ≤ (1729:ℝ) at h3
  change (-1271:ℝ) ≤ (1000:ℝ)*x 4 ∧ (1000:ℝ)*x 4 ≤ (-1267:ℝ) at h4
  change (-1359:ℝ) ≤ (1000:ℝ)*x 5 ∧ (1000:ℝ)*x 5 ≤ (-1355:ℝ) at h5
  change (432:ℝ) ≤ (1000:ℝ)*x 6 ∧ (1000:ℝ)*x 6 ≤ (436:ℝ) at h6
  change (-2190:ℝ) ≤ (1000:ℝ)*x 7 ∧ (1000:ℝ)*x 7 ≤ (-2186:ℝ) at h7
  change (-398:ℝ) ≤ (1000:ℝ)*x 8 ∧ (1000:ℝ)*x 8 ≤ (-394:ℝ) at h8
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    x 6-x 5 < x 0+x 2-x 5-x 6-x 6 ∧ x 8-x 7 < x 0+x 4-x 7-x 8-x 8
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h0.1]
  · linarith only [h1.1]
  · linarith only [h3.1]
  · linarith only [h5.2,h6.1]
  · linarith only [h7.2,h8.1]
  · linarith only [h0.1,h2.1,h6.2]
  linarith only [h0.1,h4.1,h8.2]

lemma Contact.seventh_neg (h : Contact x) : delta x 7 < 0 := by
  have hw : (0:ℝ) < weight 7 := Nat.cast_pos.mpr (weight_pos _)
  have he := (map_diff Entry.compatible valid_coord 7).offset h.mem
  let c := Table.difference (trunk coord) 7
  have hs : 2*(c.mag:ℝ) < -(c.center:ℝ)*R := by exact_mod_cast seventh
  have ht : 2*(c.mag:ℝ)*radius < -(c.center:ℝ) := by
    rw [radius,← div_eq_mul_inv,div_lt_iff₀ (Nat.cast_pos.mpr R_pos)]
    exact hs
  rw [eval_gap] at he
  apply neg_of_mul_neg_right _ hw.le
  linarith only [(abs_le.mp he).2,ht]

lemma Contact.heavier_pos (h : Contact x) : 0 < heavier vars x := by
  have he := (map_heavier Entry.compatible valid_coord).offset h.mem
  let c := heavier coord
  have hs : 2*(c.mag:ℝ) < (c.center:ℝ)*R := by exact_mod_cast weighted
  have ht : 2*(c.mag:ℝ)*radius < (c.center:ℝ) := by
    rw [radius,← div_eq_mul_inv,div_lt_iff₀ (Nat.cast_pos.mpr R_pos)]
    exact hs
  linarith only [(abs_le.mp he).1,ht]

end Certificate

end Sharp

end Three

end MMSE
