import AYRows

/-! # A regular zero of the preconditioned equations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp


namespace Certificate

def step (x : Nine) (i : Fin 9) := x i - correction vars i x / Λ

variable {x y : Nine}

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
    change dist (step x) (step y) ≤ ((1/2 : ℝ≥0):ℝ) * dist (x:Nine) (y:Nine)
    rw [dist_eq_norm,dist_eq_norm]
    simpa using step_lipschitz x.property y.property
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete step_box hc point_mem (edist_ne_top _ _)
  refine ⟨x,hx,fun i => ?_⟩
  have hi : x i - correction vars i x / Λ = x i := congrFun hf i
  exact (div_eq_zero_iff.mp (sub_eq_self.mp hi)).resolve_right hΛ



structure Contact (x : Nine) : Prop where
  mem : x ∈ box
  zero : ∀ i, correction vars i x = 0

lemma contact : ∃ x, Contact x := by
  obtain ⟨x,hx,h⟩ := fixed
  exact ⟨x,hx,h⟩

lemma Contact.interior (h : Contact x) : box ∈ 𝓝 x := by
  have he : step x = x := by ext i; simp only [step,h.zero,zero_div,sub_zero]
  have hh := (norm_sub_le_norm_sub_add_norm_sub (step x) (step point) point).trans
    (add_le_add (step_lipschitz h.mem point_mem) step_initial)
  rw [he] at hh
  apply Metric.closedBall_mem_nhds_of_mem
  rw [Metric.mem_ball,dist_eq_norm]
  linarith only [hh,norm_point h.mem,radius_pos]

open Design

lemma Contact.contract (h : Contact x) {u : Nine}
    (hd : HasDerivAt (fun t : ℝ => step (x+t • u)) u 0) : u = 0 := by
  have hx : ∀ᶠ t : ℝ in 𝓝[≠] 0, x+t • u ∈ box := by
    have ht := (line_deriv x u).continuousAt
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (by simpa using h.interior)
  have hu : ‖u‖ ≤ 1/2 * ‖u‖ := by
    apply le_of_tendsto hd.tendsto_slope_zero.norm
    filter_upwards [self_mem_nhdsWithin,hx] with t ht hxt
    have hn : t ≠ 0 := ht
    simp only [zero_add,zero_smul,add_zero,norm_smul,norm_inv]
    refine (mul_le_mul_of_nonneg_left (step_lipschitz hxt h.mem) (by positivity)).trans_eq ?_
    rw [add_sub_cancel_left,norm_smul]
    field_simp
  exact norm_le_zero_iff.mp (by linarith only [hu])

lemma apply_correction (x : Nine) (i : Fin 9) :
    correction vars i x =
      mix (fun j => (factor j:ℤ) • equations vars j x) i := by
  simp only [correction,mix,Pi.add_apply,Pi.smul_apply]

lemma Contact.equation_kernel (h : Contact x) {u : Nine}
    (hd : ∀ i, Stationary (fun t : ℝ => equations vars i (x+t • u))) : u = 0 := by
  refine h.contract (hasDerivAt_pi.mpr fun i => ?_)
  have hh (j : Fin 9) := ((hd j).zsmul (factor j:ℤ)).zsmul (U i j)
  have he : HasDerivAt (fun t : ℝ => correction vars i (x+t • u)) 0 0 := by
    simp only [apply_correction]
    exact ((((((((hh 0).add (hh 1)).add (hh 2)).add (hh 3)).add (hh 4)).add
      (hh 5)).add (hh 6)).add (hh 7)).add (hh 8)
  simpa only [zero_div,sub_zero] using
    (hasDerivAt_pi.mp (line_deriv x u) i).sub (he.div_const (Λ:ℝ))

end Certificate

end Sharp

end Three

end MMSE
