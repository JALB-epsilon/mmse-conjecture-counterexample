import HPLGaussian

/-! # Leading coefficients from the primitive recursion -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

variable {F : ℂ → ℂ → ℂ} {U : Set ℂ} {d C : ℝ} {n : ℕ}

/-- Iterating integration by parts leaves endpoint terms smaller than every power of s. -/
private lemma Disk.remainder (h : Disk F (closedBall 0 d) d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hU : closedBall (0:ℂ) d ⊆ U) (hr : ∀ i < n, Regular F i) (m : ℕ) :
    Tendsto (fun s : ℝ =>
      (localIntegral F d s / (s:ℂ)^n - localIntegral (residual F n) d s) / (s:ℂ)^m)
      (𝓝[>] 0) (𝓝 0) := by
  induction n generalizing m with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [small (half_pos hd)] with s hs
    have hb : ‖(s:ℂ)‖ ≤ d/2 := (Complex.norm_of_nonneg hs.1.le).trans_le hs.2
    have hEq : localIntegral F d s = localIntegral (residual F 0) d s := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (gauss s t * ·) (h.residual_zero hd hb (lift_interval hd le_rfl ht)).symm
    rw [pow_zero,div_one,hEq,sub_self,zero_div]
  | succ n ih =>
    have ht := ih (fun i hi => hr i (Nat.lt_succ_of_lt hi)) (m+1)
    have h₁ := boundary hd.ne' m (prim F (n+1) d)
    have h₂ := boundary (neg_ne_zero.mpr hd.ne') m (prim F (n+1) (↑(-d) : ℂ))
    have hlim := ht.add (h₁.sub h₂)
    rw [sub_zero,add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [small (half_pos hd)] with s hs
    simp only [localIntegral]
    rw [h.real_step hd hC H hU (hr n (Nat.lt_succ_self n)) hd le_rfl hs.1 hs.2,
      pow_succ, pow_succ]
    ring

/-- When the lower constant terms vanish, the nth residual gives the Gaussian coefficient. -/
theorem Disk.order_limit (h : Disk F (closedBall 0 d) d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hU : closedBall (0:ℂ) d ⊆ U) (hr : ∀ i < n, Regular F i) :
    Tendsto (fun s : ℝ => localIntegral F d s / (s:ℂ)^n / (√s:ℂ)) (𝓝[>] 0)
      (𝓝 ((√(2*π):ℂ) * (layer F n 0 - deriv (prim F n) 0))) := by
  have ht := h.remainder hd hC H hU hr 1
  have hsqrt : Tendsto (fun s : ℝ => (√s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).ofReal
  have hlim := (ht.mul hsqrt).add (gaussian_limit hd (h.residual_cont hd hC H hU n))
  rw [zero_mul,zero_add, residual, h.tail_eq hd hC (s := 0) (by simp; positivity)
    (mem_closedBall_self hd.le) n, zero_mul,add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hpos : 0 < s := hs
  have hsq : (√s:ℂ)^2 = (s:ℂ) := by exact_mod_cast Real.sq_sqrt hpos.le
  have hp : (√s:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [pow_one,div_mul_eq_mul_div,mul_div_assoc]
  rw [show (√s:ℂ)/(s:ℂ) = (√s:ℂ)⁻¹ by rw [← hsq]; field_simp]
  ring

private lemma analytic_moment_zero (A : Model) (k : ℕ) :
    AnalyticAt ℂ (Function.uncurry (A.moment k)) (0,0) := by
  unfold Function.uncurry Model.moment Model.tilt
  refine Finset.analyticAt_fun_sum _ ?_
  intro x _
  have h : AnalyticAt ℂ
      (fun u : ℂ × ℂ => (x : ℂ) * u.2 - u.1 * (x : ℂ)^2 / 2) (0,0) :=
    (analyticAt_const.mul analyticAt_snd).sub (analyticAt_fst.mul analyticAt_const).div_const
  exact (analyticAt_const.mul h.cexp).mul analyticAt_const

private lemma analytic_sym_zero (A : Model) :
    AnalyticAt ℂ (Function.uncurry A.sym) (0,0) := by
  have h0 : A.moment 0 0 0 = 1 := by
    simp [Model.moment,Model.tilt, ← Complex.ofReal_sum,A.total]
  have hC : AnalyticAt ℂ (Function.uncurry A.cost) (0,0) :=
    (analytic_moment_zero A 2).sub (((analytic_moment_zero A 1).pow 2).div
      (analytic_moment_zero A 0) (show A.moment 0 0 0 ≠ 0 by rw [h0]; exact one_ne_zero))
  have hneg : AnalyticAt ℂ (Function.uncurry A.cost) (0,-(0:ℂ)) := by simpa using hC
  exact hC.add (hneg.comp (f := fun p : ℂ × ℂ => (p.1,-p.2)) (x := (0,0))
    (analyticAt_fst.prod analyticAt_snd.neg))

lemma error_region (A B : Model) : ∃ U : Set ℂ, Region (error A B) U := by
  let V := {z : ℂ | AnalyticAt ℂ (Function.uncurry (error A B)) (0,z)}
  have ho : IsOpen V := (isOpen_analyticAt ℂ (Function.uncurry (error A B))).preimage
    (show Continuous (fun z : ℂ => ((0:ℂ),z)) from continuous_const.prodMk continuous_id)
  exact ⟨V,ho,(analytic_sym_zero A).sub (analytic_sym_zero B),fun _ h => h⟩

/-- The coefficient of the MMSE difference after all lower orders agree. -/
def discrepancy (A B : Model) (n : ℕ) : ℂ :=
  (layer (error A B) n 0 - deriv (prim (error A B) n) 0) / 2

lemma discrepancy_zero (A B : Model) (n : ℕ) :
    discrepancy A B n = 0 ↔ Regular (error A B) n := by
  simp only [discrepancy,div_eq_zero_iff, sub_eq_zero, (two_ne_zero : (2:ℂ) ≠ 0),or_false,Regular]
  exact eq_comm

variable {A B : Model} {μ ν : Measure ℝ}

private lemma local_order (A B : Model) (hr : ∀ i < n, Regular (error A B) i) :
    ∃ d > 0, Tendsto (fun s : ℝ =>
      (↑((insideMM A.S A.p d s - insideMM B.S B.p d s)/s^n):ℂ))
      (𝓝[>] 0) (𝓝 (discrepancy A B n)) := by
  obtain ⟨U,H⟩ := error_region A B
  obtain ⟨d,hd,_,hU,C,hC,h⟩ := H.disk H.zero
  have hc : (√(2*π):ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(2*π) ≠ 0)
  have ht := (h.order_limit hd hC H hU hr).div_const ((√(2*π):ℂ) * 2)
  rw [mul_div_mul_left _ _ hc] at ht
  refine ⟨d,hd,ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (√s:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (show 0 < s from hs)).ne'
  rw [localIntegral,local_error_integral A B hs hd]
  push_cast
  field_simp

theorem mmse_order_limit (ha : Realizes μ A) (hb : Realizes ν B)
    (hr : ∀ i < n, Regular (error A B) i) :
    Tendsto (fun s : ℝ => (↑((mmse μ s - mmse ν s)/s^n):ℂ))
      (𝓝[>] 0) (𝓝 (discrepancy A B n)) := by
  obtain ⟨d,hd,hlim⟩ := local_order A B hr
  have he := ((negligible_complement A.mass_pos hd n).sub
    (negligible_complement B.mass_pos hd n)).ofReal
  rw [sub_zero,Complex.ofReal_zero] at he
  have ht := hlim.add he
  rw [add_zero] at ht
  refine ht.congr (fun s => ?_)
  rw [ha.2,hb.2,← Complex.ofReal_add]
  congr 1
  ring

theorem real_order_limit (ha : Realizes μ A) (hb : Realizes ν B)
    (hr : ∀ i < n, Regular (error A B) i) :
    ∃ c : ℝ, (c:ℂ) = discrepancy A B n ∧
      Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^n) (𝓝[>] 0) (𝓝 c) := by
  have ht := mmse_order_limit ha hb hr
  have hl := Complex.continuous_re.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,Complex.ofReal_re] at hl
  exact ⟨_,tendsto_nhds_unique hl.ofReal ht,hl⟩

end Primitive

end Low

end MMSE
