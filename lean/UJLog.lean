import UMHorizontal

/-! # A single-valued logarithm of cosh on the residue contour -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

def step (z : ℂ) := (1 + Complex.exp (-2*z))/2

def L (z : ℂ) := z + Complex.log (step z)

def pole (N : ℝ) (z : ℂ) := 2 * ((N:ℂ) + L z - π*I)

def res (N : ℝ) (ζ z : ℂ) :=
  pole N z ^ expo ζ * Complex.exp (-z^2 / (2*pole N z)) * (Complex.tanh z)^2

def span := 2*π
def direction := 1-I
def diag (r : ℝ) := (r:ℂ)*direction

lemma span_pos : 0 < span := by unfold span; positivity
lemma span_lower : 6 ≤ span := by unfold span; linarith [Real.pi_gt_three]
lemma span_upper : span ≤ 7 := by unfold span; linarith [Real.pi_lt_d2]

lemma diag_line (r : ℝ) : diag r = line r (-r) := by
  unfold diag direction line
  push_cast
  ring

@[simp] lemma diag_re (r : ℝ) : (diag r).re = r := by rw [diag_line,line_re]
@[simp] lemma diag_im (r : ℝ) : (diag r).im = -r := by rw [diag_line,line_im]
@[simp] lemma diag_zero : diag 0 = 0 := by simp [diag]

variable {z : ℂ} {r N : ℝ}

lemma step_nz (h : 0 < (step z).re) : step z ≠ 0 := by
  intro he
  simp [he] at h

lemma step_real (r : ℝ) : step r = (((1+Real.exp (-2*r))/2 : ℝ) : ℂ) := by
  unfold step
  push_cast
  rfl

lemma step_real_pos (r : ℝ) : 0 < (step r).re := by
  rw [step_real,Complex.ofReal_re]
  positivity

lemma step_pos (h : 0 < z.re) : 0 < (step z).re := by
  have hb : ‖Complex.exp (-2*z)‖ < 1 := by
    rw [Complex.norm_exp,Real.exp_lt_one_iff]
    norm_num [Complex.mul_re]
    linarith
  rw [step,Complex.div_ofNat_re,Complex.add_re,Complex.one_re]
  linarith [neg_le_abs (Complex.exp (-2*z)).re,
    Complex.abs_re_le_norm (Complex.exp (-2*z))]

lemma cosh_factor (z : ℂ) : Complex.cosh z = Complex.exp z * step z := by
  rw [Complex.cosh, step,← mul_div_assoc,mul_add,mul_one,← Complex.exp_add,
    show z + -2*z = -z by ring]

lemma exp_L (h : 0 < (step z).re) : Complex.exp (L z) = Complex.cosh z := by
  rw [L,Complex.exp_add,Complex.exp_log (step_nz h),cosh_factor]

lemma cosh_nz (h : 0 < (step z).re) : Complex.cosh z ≠ 0 := by
  rw [← exp_L h]
  exact Complex.exp_ne_zero _

lemma L_real (r : ℝ) : L r = (Real.log (Real.cosh r) : ℂ) := by
  have hi : (L r).im = 0 := by
    rw [L,step_real,← Complex.ofReal_log (by positivity)]
    simp
  rw [Complex.ofReal_log (Real.cosh_pos r).le,Complex.ofReal_cosh,
    ← exp_L (step_real_pos r),Complex.log_exp (by rw [hi]; linarith [Real.pi_pos])
      (by rw [hi]; exact Real.pi_pos.le)]

@[simp] lemma L_zero : L 0 = 0 := by simpa using L_real 0

lemma L_bottom (r : ℝ) : L (line r (-span)) = L r - span*I := by
  have he : step (line r (-span)) = step r := by
    unfold step line span
    push_cast
    rw [show -2*((r:ℂ) + -(2*π)*I) = -2*r + (2*π*I + 2*π*I) by ring,
      Complex.exp_add,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul,mul_one]
  rw [L,L,he,line,Complex.ofReal_neg]
  ring

lemma pole_real (N r : ℝ) : pole N r = point (level N r) := by
  rw [pole,L_real,level,point_eq,Complex.ofReal_add]

lemma res_real (N : ℝ) (ζ : ℂ) (r : ℝ) : res N ζ r = rawRes N ζ r := by
  rw [res,pole_real,rawRes,num,Complex.ofReal_tanh]

lemma rawRes_even (N : ℝ) (ζ : ℂ) (r : ℝ) : rawRes N ζ (-r) = rawRes N ζ r := by
  simp only [rawRes,num,level,Real.cosh_neg,Real.tanh_neg,Complex.ofReal_neg,neg_sq]

lemma L_diag_neg (hr : 0 < r) : (L (diag r)).im < 0 := by
  have hs := step_pos (z:=diag r) (by rwa [diag_re])
  have harg := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hs))).2
  have hi : (L (diag r)).im = -r + (step (diag r)).arg := by
    rw [L,Complex.add_im,diag_im,Complex.log_im]
  by_contra! hn
  have hr' : r < π := by linarith [Real.pi_pos]
  have hp : 0 ≤ (Complex.exp (L (diag r))).im := by
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith))
  rw [exp_L hs,diag_line,line,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ← Complex.ofReal_cosh,← Complex.ofReal_sinh,← Complex.ofReal_cos,← Complex.ofReal_sin] at hp
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Real.sin_neg,mul_zero,zero_mul,mul_one,zero_add,add_zero] at hp
  have := mul_pos (Real.sinh_pos_iff.mpr hr) (Real.sin_pos_of_pos_of_lt_pi hr hr')
  linarith

end MMSE.Inverse.Mellin
