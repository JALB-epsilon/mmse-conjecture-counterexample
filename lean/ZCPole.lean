import ZCTaylor

/-! # Cancellation at the limiting poles -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Contour

variable {N D : ℂ → ℂ} {c w : ℂ} {R : ℝ}

/-- Dividing an even entire denominator by the two linear factors at opposite zeros. -/
def test (D : ℂ → ℂ) (w : ℂ) := dslope (dslope D w) (-w)

lemma test_entire (hD : Differentiable ℂ D) : Differentiable ℂ (test D w) := by
  rw [test, ← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem,
    Complex.differentiableOn_dslope univ_mem, differentiableOn_univ]
  exact hD

lemma test_value (hd : ∀ z, D (-z) = D z) (h0 : D w = 0) (hw : -w ≠ w)
    {z : ℂ} (hz : z ≠ w) (hz' : z ≠ -w) :
    test D w z = D z / (z^2 - w^2) := by
  rw [test, dslope_of_ne _ hz', slope_def_field,
    dslope_of_ne _ hz, dslope_of_ne _ hw, slope_def_field, slope_def_field, hd w, h0,
    sub_zero, sub_zero, zero_div, sub_zero, div_div, sub_neg_eq_add,
    sq_sub_sq, mul_comm (z + w)]

lemma pole_integrand (hd : ∀ z, D (-z) = D z) (h0 : D w = 0) (hw : -w ≠ w)
    {z : ℂ} (hz : z ≠ w) (hz' : z ≠ -w) (hD : D z ≠ 0) :
    (test D w z + test D w (-z)) * (N z / D z) =
      (z - w)⁻¹ • (2 * N z / (z + w)) := by
  have hnz : -z ≠ w := fun h => hz' (by rw [← h, neg_neg])
  rw [test_value hd h0 hw hz hz', test_value hd h0 hw hnz (fun e => hz (neg_injective e)), hd z,
    neg_sq, sq_sub_sq, smul_eq_mul]
  have h₁ := sub_ne_zero.mpr hz
  have h₂ : z + w ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hz'
  field_simp
  ring

lemma zero_of_even_moments (hR : 0 < R) (hw : w ∈ ball c R)
    (hw' : -w ∉ closedBall c R)
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (hd : ∀ z, D (-z) = D z) (h0 : D w = 0)
    (h1 : ∀ z ∈ sphere c R, D z ≠ 0)
    (hm : ∀ n : ℕ, (∮ z in C(c,R), z^(2*n) * (N z / D z)) = 0) :
    N w = 0 := by
  have hn (z : ℂ) (hz : z ∈ closedBall c R) : z ≠ -w := by
    rintro rfl
    exact hw' hz
  have hwne : -w ≠ w := (hn w (ball_subset_closedBall hw)).symm
  have hden (z : ℂ) (hz : z ∈ closedBall c R) : z + w ≠ 0 := by
    simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (hn z hz)
  have hQ : DifferentiableOn ℂ (fun z => 2 * N z / (z + w)) (closedBall c R) :=
    DifferentiableOn.fun_div (by fun_prop) (by fun_prop) hden
  have hH : ContinuousOn (fun z => N z / D z) (sphere c R) :=
    hN.continuous.continuousOn.div hD.continuous.continuousOn h1
  have hz := sym_entire_integral_zero hR hH hm (test_entire (w := w) hD)
  have heq : (2 * (π : ℂ) * Complex.I) • (2 * N w / (w + w)) = 0 := by
    rw [← hQ.circleIntegral_sub_inv_smul hw, ← hz]
    exact circleIntegral.integral_congr hR.le (fun z h =>
      (pole_integrand hd h0 hwne (sphere_disjoint_ball.ne_of_mem h hw)
        (hn z (sphere_subset_closedBall h)) (h1 z h)).symm)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hconst := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
  rw [smul_eq_mul, mul_eq_zero_iff_left hconst, div_eq_zero_iff] at heq
  exact (mul_eq_zero.mp (heq.resolve_right (hden w (ball_subset_closedBall hw)))).resolve_left
    two_ne_zero

end Contour

/-- The numerator vanishes at every enclosed zero whose negative lies outside the closed disk. -/
theorem pole_test {F : ℂ → ℂ → ℂ} {c w : ℂ} {R a : ℝ} {N D : ℂ → ℂ}
    (hR : 0 < R) (hw : w ∈ ball c R) (hw' : -w ∉ closedBall c R)
    (ha : ∀ t : ℝ, 0 < t → ∀ z ∈ sphere c R, AnalyticAt ℂ (Function.uncurry F) (-(t : ℂ), z))
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, Vanish F (-(t : ℂ)) c R)
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (hd : ∀ z, D (-z) = D z) (h0 : D w = 0) (h1 : ∀ z ∈ sphere c R, D z ≠ 0)
    (he : ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ z ∈ sphere c R,
      ‖(Real.exp (a * t) : ℂ) * F (-(t : ℂ)) z - N z / D z‖ ≤ C * Real.exp (-b * t)) :
    N w = 0 := by
  have hh : AnalyticOnNhd ℂ (fun z => N z / D z) (sphere c R) :=
    fun z hz => (hN.analyticAt z).div (hD.analyticAt z) (h1 z hz)
  exact Contour.zero_of_even_moments hR hw hw' hN hD hd h0 h1
    (Contour.even_moments_of_limit hR.le ha hv hh he)

end Low

end MMSE
