import UJSegment

/-! # Analytic coefficients for the quadratic expansion on the diagonal -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

def J (r : ℝ) := direction^2 * dslope (dslope L 0) 0 (diag r)
def W (r : ℝ) := direction * dslope Complex.tanh 0 (diag r)
def logSlope := dslope (fun z : ℂ => Complex.log (1+z)) 0

lemma direction_sq : direction^2 = -2*I := by
  rw [direction,sub_sq,Complex.I_sq]
  ring

lemma direction_ne : direction ≠ 0 := by
  intro he
  have h := direction_sq
  simp [he] at h

@[simp] lemma J_zero : J 0 = -I := by
  rw [J,diag_zero,dslope_same,slopeL_deriv,direction_sq]
  ring

@[simp] lemma W_zero : W 0 = direction := by
  rw [W,diag_zero,dslope_same,tanh_deriv_zero,mul_one]

lemma log_deriv : HasDerivAt (fun z : ℂ => Complex.log (1+z)) 1 0 := by
  exact (((hasDerivAt_id' (0:ℂ)).const_add 1).clog (by simp)).congr_deriv (by simp)

@[simp] lemma logSlope_zero : logSlope 0 = 1 := by
  rw [logSlope,dslope_same,log_deriv.deriv]

lemma logSlope_mul (w : ℂ) : w * logSlope w = Complex.log (1+w) := by
  rw [logSlope,dslope_zero_mul,add_zero,Complex.log_one,sub_zero]

lemma J_mul (r : ℝ) : (r:ℂ)^2 * J r = L (diag r) := by
  have h₀ : dslope L 0 0 = 0 := by rw [dslope_same,L_deriv zero_good,Complex.tanh_zero]
  rw [J,← mul_assoc,← mul_pow,← diag,sq, mul_assoc,dslope_zero_mul,h₀,sub_zero,
    dslope_zero_mul,L_zero,sub_zero]

lemma W_mul (r : ℝ) : (r:ℂ) * W r = Complex.tanh (diag r) := by
  rw [W,← mul_assoc,← diag,dslope_zero_mul,Complex.tanh_zero,sub_zero]

variable {r : ℝ}

lemma diag_cont : Continuous diag := by unfold diag; fun_prop

lemma J_cont (hr : 0 ≤ r) : ContinuousAt J r := by
  have h := (Complex.differentiableOn_dslope (good_open.mem_nhds zero_good)).mpr slopeL_diff
  exact continuousAt_const.mul
    ((h.differentiableAt (good_open.mem_nhds (diag_good hr))).continuousAt.comp
      diag_cont.continuousAt)

lemma W_cont (hr : 0 ≤ r) : ContinuousAt W r := by
  have h := (Complex.differentiableOn_dslope (f:=Complex.tanh)
    (good_open.mem_nhds zero_good)).mpr fun _ hz => (tanh_diff hz).differentiableWithinAt
  exact continuousAt_const.mul
    ((h.differentiableAt (good_open.mem_nhds (diag_good hr))).continuousAt.comp
      diag_cont.continuousAt)

lemma logSlope_cont : ContinuousAt logSlope 0 :=
  continuousAt_dslope_same.mpr log_deriv.differentiableAt

lemma J_neg (hr : 0 ≤ r) : (J r).im < 0 := by
  rcases hr.eq_or_lt with he|hp
  · rw [← he,J_zero,Complex.neg_im,Complex.I_im]; norm_num
  have hh := L_diag_neg hp
  rw [← J_mul,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero] at hh
  exact neg_of_mul_neg_right hh (sq_nonneg r)

end MMSE.Inverse.Mellin
