import ZCMoments

/-! # Entire test functions on the contour -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Contour

variable {H G : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- A uniformly summable family of zero contour integrals has zero integral. -/
lemma integral_eq_zero_of_series {M : ℕ → ℂ → ℂ} {u : ℕ → ℝ}
    (hR : 0 < R) (hG : CircleIntegrable G c R)
    (hM : ∀ n, CircleIntegrable (M n) c R)
    (hzero : ∀ n, (∮ z in C(c,R), M n z) = 0)
    (ht : ∀ z ∈ sphere c R, HasSum (fun n => M n z) (G z))
    (hu : Summable u) (hb : ∀ n, ∀ z ∈ sphere c R, ‖M n z‖ ≤ u n) :
    (∮ z in C(c,R), G z) = 0 := by
  refine norm_le_zero_iff.mp <| le_of_forall_gt_imp_ge_of_dense (fun ε hε => ?_)
  have hpos : 0 < 2 * π * R := by positivity
  obtain ⟨s, hs⟩ := (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum hu hb)
    (ε / (2 * π * R)) (div_pos hε hpos)).exists
  have bound : ∀ z ∈ sphere c R, ‖G z - ∑ n ∈ s, M n z‖ ≤ ε / (2 * π * R) := by
    intro z hz
    simpa only [dist_eq_norm, (ht z hz).tsum_eq] using (hs z hz).le
  have hs' : ∀ n ∈ s, CircleIntegrable (M n) c R := fun n _ => hM n
  have h := circleIntegral.norm_integral_le_of_norm_le_const hR.le bound
  rw [circleIntegral.integral_sub hG (CircleIntegrable.fun_sum s hs'),
    circleIntegral.integral_fun_sum hs', Finset.sum_eq_zero (fun n _ => hzero n),
    sub_zero, mul_div_cancel₀ _ hpos.ne'] at h
  exact h

lemma sym_power_integral_zero
    (hm : ∀ n : ℕ, (∮ z in C(c,R), z^(2*n) * H z) = 0)
    (a : ℂ) (n : ℕ) :
    (∮ z in C(c,R), (a * z^n + a * (-z)^n) * H z) = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · have eq (z : ℂ) : (a * z^n + a * (-z)^n) * H z = (a + a) * (z^n * H z) := by
      rw [he.neg_pow]
      ring
    simp_rw [eq]
    rw [circleIntegral.integral_const_mul]
    obtain ⟨k, hk⟩ := he
    rw [hk, ← two_mul k, hm, mul_zero]
  · simp [ho.neg_pow, circleIntegral]

lemma entire_taylor {G : ℂ → ℂ} (hg : Differentiable ℂ G) :
    ∃ a : ℕ → ℂ, ∀ z, HasSum (fun n => a n * z^n) (G z) := by
  refine ⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 0, fun z => ?_⟩
  convert Complex.hasSum_taylorSeries_of_entire hg 0 z using 1
  funext n
  rw [sub_zero, smul_eq_mul, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Even moments determine the contour integral against the even part of any entire function. -/
lemma sym_entire_integral_zero (hR : 0 < R) (hh : ContinuousOn H (sphere c R))
    (hm : ∀ n : ℕ, (∮ z in C(c,R), z^(2*n) * H z) = 0)
    (hg : Differentiable ℂ G) :
    (∮ z in C(c,R), (G z + G (-z)) * H z) = 0 := by
  obtain ⟨a, ha⟩ := entire_taylor hg
  obtain ⟨B, hB⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hh
  obtain ⟨L, hL⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
    continuous_id.continuousOn
  let M (n : ℕ) (z : ℂ) := (a n * z^n + a n * (-z)^n) * H z
  have hs := (ha (L : ℂ)).summable.norm
  refine integral_eq_zero_of_series (M := M) hR ?_ ?_ (fun n => sym_power_integral_zero hm _ _)
    (fun z _ => ((ha z).add (ha (-z))).mul_right (H z)) ((hs.add hs).mul_right B) ?_
  · exact ContinuousOn.circleIntegrable hR.le
      ((hg.continuous.add (hg.continuous.comp continuous_neg)).continuousOn.mul hh)
  · intro n
    have hc : Continuous (fun z : ℂ => a n * z^n + a n * (-z)^n) := by fun_prop
    exact ContinuousOn.circleIntegrable hR.le (hc.continuousOn.mul hh)
  · intro n z hz
    have hzn : ‖z‖ ≤ ‖(L : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hL z hz).trans (le_abs_self L)
    unfold M
    rw [norm_mul]
    refine mul_le_mul ((norm_add_le _ _).trans ?_) (hB z hz)
      (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    simp only [norm_mul, norm_pow, norm_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hzn n) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzn n) (norm_nonneg _))

end Contour

end Low

end MMSE
