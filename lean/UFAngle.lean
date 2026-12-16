import UFStrip
import UDAnalytic
import UFInversion

/-! # A strip estimate for the logarithmic signal variable -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

open Complex (I)

variable {f g : ℝ → ℝ} {a b c x y A θ ω : ℝ}

def width (A : ℝ) := π / (A + 10 * Real.log A + 4)

lemma width_pos (hA : 16 ≤ A) : 0 < width A :=
  div_pos Real.pi_pos (by linarith [Real.log_nonneg (by linarith : 1 ≤ A)])

lemma pi_div_width (A : ℝ) : π / width A = A + 10 * Real.log A + 4 := by
  unfold width
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ Real.pi_ne_zero]

lemma log_sector (hA : 16 ≤ A) {z : ℂ} (hz : |z.im| ≤ width A) : Sector A (Complex.exp z) := by
  have ht : 0 < A + 10 * Real.log A :=
    by linarith [Real.log_nonneg (by linarith : 1 ≤ A)]
  have hc : 1 - |z.im| ≤ Real.cos z.im := by
    have h := Real.abs_cos_sub_cos_le 0 z.im
    simp only [Real.cos_zero,zero_sub,abs_neg] at h
    linarith [(le_abs_self _).trans h]
  have hw : width A < 1 := by
    apply (div_lt_one (by linarith : 0 < A + 10 * Real.log A + 4)).mpr
    linarith [Real.pi_lt_four]
  refine ⟨hA,?_,?_⟩
  · rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (by linarith)
  rw [Complex.exp_re,Complex.exp_im,abs_mul,abs_of_pos (Real.exp_pos _),
    mul_left_comm (π / _) (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.abs_sin_le_abs.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  have he := (le_div_iff₀ (show 0 < A + 10 * Real.log A + 4 by linarith)).mp hz
  nlinarith [mul_le_mul_of_nonneg_left hc Real.pi_pos.le,
    mul_le_mul_of_nonneg_left Real.pi_lt_four.le (abs_nonneg z.im)]

lemma weight_balance (hθ : 0 < θ) (t : ℝ) :
    2 * √(π * |t|) - θ * |t| ≤ π / θ := by
  apply (le_div_iff₀ hθ).mpr
  have h := sq_nonneg (√π - θ*√|t|)
  rw [Real.sqrt_mul Real.pi_pos.le]
  nlinarith [Real.sq_sqrt Real.pi_pos.le,congrArg (θ^2 * ·) (Real.sq_sqrt (abs_nonneg t))]

lemma cost_balance (hθ : 0 < θ) (t : ℝ) :
    cost t * Real.exp (-θ*|t|) ≤ Real.exp (π/θ) := by
  rw [cost,← Real.exp_add,neg_mul,← sub_eq_add_neg]
  exact Real.exp_le_exp.mpr (weight_balance hθ t)

def trans (F : ℂ → ℂ) (ζ : ℂ) :=
  ∫ x : ℝ, Complex.exp (-I*ζ*x) * F (Complex.exp x)

lemma transform_norm (ζ z : ℂ) :
    ‖Complex.exp (-I*ζ*z)‖ =
    Real.exp (ζ.re*z.im) * Real.exp (ζ.im*z.re) := by
  rw [Complex.norm_exp,← Real.exp_add]
  simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.neg_im,Complex.I_im,
    Complex.mul_im]
  congr 1
  ring


end Inverse

end MMSE
