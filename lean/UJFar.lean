import UJDiff

/-! # The half strip to the right of the diagonal segment -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

structure Far (N : ℝ) (z : ℂ) : Prop where
  large : 10000 ≤ N
  loc : span ≤ z.re
  depth : z.im ∈ Icc (-span) 0

variable {z : ℂ} {r N : ℝ}

namespace Far

lemma pos (h : Far N z) : 0 < z.re := span_pos.trans_le h.loc

lemma good (h : Far N z) : z ∈ Mellin.good := step_pos h.pos

lemma exp_small (h : Far N z) : ‖Complex.exp (-2*z)‖ ≤ 1/2 := by
  rw [Complex.norm_exp]
  norm_num [Complex.mul_re]
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2*z.re),
    h.loc,span_lower])

lemma step_norm (h : Far N z) : 1/4 ≤ ‖step z‖ ∧ ‖step z‖ ≤ 1 := by
  rw [step,norm_div]
  have hu := norm_add_le (1:ℂ) (Complex.exp (-2*z))
  have hl := norm_sub_norm_le (1:ℂ) (-Complex.exp (-2*z))
  rw [sub_neg_eq_add,norm_neg,norm_one] at hl
  rw [norm_one] at hu
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  constructor <;> linarith [h.exp_small]

lemma tanh_bound (h : Far N z) : ‖Complex.tanh z‖ ≤ 4 := by
  have hs : Complex.sinh z = Complex.exp z * ((1-Complex.exp (-2*z))/2) := by
    rw [Complex.sinh,← mul_div_assoc,mul_sub,mul_one,← Complex.exp_add,
      show z + -2*z = -z by ring]
  rw [Complex.tanh_eq_sinh_div_cosh,hs,cosh_factor,mul_div_mul_left _ _
    (Complex.exp_ne_zero _),norm_div,norm_div]
  have hl := h.step_norm.1
  have hu := norm_sub_le (1:ℂ) (Complex.exp (-2*z))
  rw [div_le_iff₀ (by linarith : 0 < ‖step z‖)]
  rw [norm_one] at hu
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [h.exp_small]

lemma L_re (h : Far N z) : z.re - 2 ≤ (L z).re ∧ (L z).re ≤ z.re := by
  rw [L,Complex.add_re,Complex.log_re]
  have hs := h.step_norm
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) hs.1
  rw [show (1/4:ℝ) = (2^2:ℝ)⁻¹ by norm_num,Real.log_inv,Real.log_pow] at hl
  norm_num at hl
  constructor
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · linarith [Real.log_nonpos (norm_nonneg _) hs.2]

lemma L_im (h : Far N z) : -(5*π/2) ≤ (L z).im ∧ (L z).im ≤ π/2 := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (.inl (show 0 < (step z).re from h.good)))
  rw [L,Complex.add_im,Complex.log_im]
  have hl : -(2*π) ≤ z.im := h.depth.1
  constructor <;> linarith [h.depth.2]

lemma re_bound (h : Far N z) :
    199/100 * (N+z.re) ≤ (pole N z).re ∧ (pole N z).re ≤ 2 * (N+z.re) := by
  rw [pole_re]
  constructor <;> linarith [h.L_re.1,h.L_re.2,h.large,h.pos]

lemma pole_pos (h : Far N z) : 0 < (pole N z).re := by
  linarith [h.re_bound.1,h.large,h.pos]

lemma im_bound (h : Far N z) : -32 ≤ (pole N z).im ∧ (pole N z).im ≤ -π := by
  rw [pole_im]
  constructor <;> linarith [h.L_im.1,h.L_im.2,Real.pi_lt_four]

lemma norm_bound (h : Far N z) : 1 ≤ ‖pole N z‖ ∧ ‖pole N z‖ ≤ 201/100 * (N+z.re) := by
  constructor
  · exact le_trans (by linarith [h.re_bound.1,h.large,h.pos]) (Complex.re_le_norm _)
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos h.pole_pos,abs_of_neg (by linarith [h.im_bound.2,Real.pi_pos])]
    linarith [h.re_bound.2,h.im_bound.1,h.large,h.pos]

lemma diff (h : Far N z) (ζ : ℂ) : DifferentiableAt ℂ (res N ζ) z :=
  res_diff h.good h.pole_pos ζ

end Far

lemma pole_bottom_im (N r : ℝ) : (pole N (line r (-span))).im = -(6*π) := by
  rw [pole_im,L_bottom,L_real,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.ofReal_im,Complex.ofReal_im,Complex.I_re,span]
  ring

end MMSE.Inverse.Mellin
