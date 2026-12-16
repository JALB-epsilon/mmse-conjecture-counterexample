import AKRows

/-! # Existence of a simultaneous zero by the contraction theorem -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Witness

def step (x : Point) (i : Fin 5) := x i - correction vars i x / Λ

variable {x y : Point}

lemma step_lipschitz (hx : x ∈ box) (hy : y ∈ box) :
    ‖step x-step y‖ ≤ 1/2 * ‖x-y‖ := by
  have hp : (0:ℝ) < Λ := Nat.cast_pos.mpr Λ_pos
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  let c := correction coord i
  let f := correction vars i
  have he : (Λ:ℝ)*(step x i-step y i) =
      ((Λ:ℝ)*(x-y) i - c.grad (x-y)) - (f x-f y-c.grad (x-y)) := by
    rw [Pi.sub_apply,step,step]
    unfold f
    field_simp
    ring
  have h : c.Valid f := valid_correction i
  obtain ⟨_,hr,hm⟩ := real_checked i
  have h₁ := (row_error i c (x-y)).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have h₂ := (h.error x hx y hy).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  rw [he]
  exact (abs_sub ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma step_initial : ‖step point-point‖ ≤ radius/4 := by
  have hp : (0:ℝ) < Λ := Nat.cast_pos.mpr Λ_pos
  have hr := radius_pos
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,step,(valid_correction i).at_point,sub_right_comm,
    sub_self,zero_sub,abs_neg,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (real_checked i).1.trans_eq (by ring)

lemma step_box : MapsTo step box box := by
  intro x hx
  rw [box,Metric.mem_closedBall,dist_eq_norm]
  have hh := (norm_sub_le_norm_sub_add_norm_sub (step x) (step point) point).trans
    (add_le_add (step_lipschitz hx point_mem) step_initial)
  linarith only [hh,norm_point hx,radius_pos]

lemma fixed : ∃ x ∈ box, ∀ i, correction vars i x = 0 := by
  have hΛ : (Λ:ℝ) ≠ 0 := (Nat.cast_pos.mpr Λ_pos).ne'
  have hc : ContractingWith (1/2) (step_box.restrict step box box) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (step x) (step y) ≤ ((1/2 : ℝ≥0):ℝ) * dist (x:Point) (y:Point)
    rw [dist_eq_norm,dist_eq_norm]
    simpa using step_lipschitz x.property y.property
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete step_box hc point_mem (edist_ne_top _ _)
  refine ⟨x,hx,fun i => ?_⟩
  have hi : x i - correction vars i x / Λ = x i := congrFun hf i
  exact (div_eq_zero_iff.mp (sub_eq_self.mp hi)).resolve_right hΛ


end Witness

end Three

end MMSE
