import AKArithmetic

/-! # Bounds for the five components of the fixed-point map -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Witness

def vars (i : Fin 5) (x : Point) := scale x i

lemma grad_coord (i : Fin 5) (u : Point) :
    (coord i).grad u = scaleAt i * u i := by
  simp [Stamp.grad,coord,ite_mul]

lemma valid_coord (i : Fin 5) : (coord i).Valid (vars i) := by
  have hD : (D:ℝ) ≠ 0 := (Nat.cast_pos.mpr D_pos).ne'
  have he : vars i point = ((coord i).center:ℝ) := by
    simp only [vars,scale,scaleAt,point,coord]
    split <;> push_cast <;> field_simp
  refine ⟨he,?_,fun u => ?_,fun x _ y _ => ?_⟩
  · rw [← he,vars,scale,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hp : |point i| ≤ 3 := by
      rw [point,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D),div_le_iff₀ (Nat.cast_pos.mpr D_pos),
        ← cast_abs]
      exact_mod_cast point_bound i
    change _ ≤ ((4*scaleAt i:ℕ):ℝ)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (scaleAt i)),
      Nat.cast_nonneg (α:=ℝ) (scaleAt i)]
  · rw [grad_coord,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← Real.norm_eq_abs]
    refine mul_le_mul ?_ (norm_le_pi_norm u i) (norm_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast (show scaleAt i ≤ 4*scaleAt i by omega)
  rw [grad_coord,vars,vars,scale,scale,Pi.sub_apply,mul_sub,sub_self,abs_zero]
  have := radius_pos
  positivity

lemma valid_gap (n : ℕ) :
    (Table.difference coord n).Valid (Table.difference vars n) :=
  Stamp.compatible.map_difference valid_coord n

lemma valid_correction (i : Fin 5) :
    (correction coord i).Valid (correction vars i) := by
  have h (j : Fin 5) := ((valid_gap (j.val+3)).scale (multiplier j:ℤ)).scale (U i j)
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)

lemma row_error (i : Fin 5) (c : Stamp) (u : Point) :
    |(Λ:ℝ)*u i - c.grad u| ≤ rowSize i c * ‖u‖ := by
  have he : (Λ:ℝ)*u i - c.grad u = ∑ j, (deviation i j c:ℝ) * u j := by
    simp [Stamp.grad,deviation,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have hr : (rowSize i c:ℝ) = ∑ j, |(deviation i j c:ℝ)| := by
    simp only [rowSize,Fin.sum_univ_five,Nat.cast_add,cast_abs]
  rw [he,hr,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,← Real.norm_eq_abs (u j)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)

lemma real_checked (i : Fin 5) :
    |((correction coord i).center:ℝ)| ≤ Λ*radius/4 ∧
    (rowSize i (correction coord i):ℝ) ≤ Λ/4 ∧
    ((correction coord i).mag:ℝ)*radius ≤ Λ/4 := by
  obtain ⟨h₁,h₂,h₃⟩ := checked i
  have hp : (0:ℝ) < R := Nat.cast_pos.mpr R_pos
  refine ⟨?_,?_,?_⟩
  · rw [← cast_abs,radius,← div_eq_mul_inv,le_div_iff₀ (by norm_num),le_div_iff₀ hp,mul_comm _ 4]
    exact_mod_cast h₁
  · rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast h₂
  rw [radius,← div_eq_mul_inv,div_le_div_iff₀ hp (by norm_num),mul_comm _ 4]
  exact_mod_cast h₃


end Witness

end Three

end MMSE
