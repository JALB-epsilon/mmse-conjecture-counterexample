import UJPole

/-! # Uniform approximation of the Cauchy kernel by finite exponentials -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line line_re line_im line_zero)

variable {j r ω L x y σ : ℝ} {f : ℂ → ℂ} {n : ℕ} {z : ℂ}

def freq (σ ω : ℝ) (z : ℂ) := I * σ * (z-ω)

def Rule.kernel (q : Rule L n) (c : ℂ) :=
  ∑ i, (q.w i : ℂ) * Complex.exp (c*q.t i)

def Rule.shifted (q : Rule L n) (f : ℂ → ℂ) (σ ω : ℝ) (z : ℂ) :=
  f z * q.kernel (freq σ ω z)

lemma freq_re (σ ω : ℝ) (z : ℂ) : (freq σ ω z).re = -(σ*z.im) := by
  simp [freq,Complex.mul_re,Complex.mul_im]

lemma freq_norm (hs : |σ| = 1) (ω : ℝ) (z : ℂ) : ‖freq σ ω z‖ = ‖z-ω‖ := by
  rw [freq,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,hs,one_mul,one_mul]

lemma exp_freq_norm (σ ω : ℝ) (z : ℂ) (t : ℝ) :
    ‖Complex.exp (freq σ ω z * t)‖ = Real.exp (-(σ*z.im)*t) := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,freq_re]

lemma Rule.kernel_norm (q : Rule L n) (h : 0 ≤ σ*z.im) (ω : ℝ) :
    ‖q.kernel (freq σ ω z)‖ ≤ L/10 := by
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) q.total.le)
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (q.pos i),exp_freq_norm]
  exact mul_le_of_le_one_right (q.pos i) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (q.range i).1))

lemma Rule.shifted_diff (q : Rule L n) (hf : DifferentiableAt ℂ f z) (σ ω : ℝ) :
    DifferentiableAt ℂ (q.shifted f σ ω) z := by
  apply hf.mul
  unfold Rule.kernel freq
  fun_prop

lemma Rule.shifted_edge (q : Rule L n) (h : Cut j ω r) (hf : LocalHyp L j f)
    (hx : |x-j| = r) (hy : |y| ≤ 100000) (hs : 0 ≤ σ*y) :
    ‖q.shifted f σ ω (line x y)‖ ≤ Real.exp (-4100*L) * (L/10) := by
  rw [Rule.shifted,norm_mul]
  exact mul_le_mul (h.edge_norm hf hx hy) (q.kernel_norm (by rwa [line_im]) _)
    (norm_nonneg _) (Real.exp_nonneg _)

lemma exp_int (c : ℂ) (Y : ℝ) :
    (∫ t : ℝ in 0..Y, Complex.exp (c*t)) * c = Complex.exp (c*Y)-1 := by
  have he : Complex.exp (c*(↑(0:ℝ):ℂ)) = 1 := by simp
  erw [← intervalIntegral.integral_mul_const]
  rw [← he]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t : ℝ => Complex.exp (c*t)) (fun x _ => ?_) ?_
  · simpa only [mul_one] using ((Mellin.ofReal_deriv x).const_mul c).cexp
  · exact (show Continuous (fun t : ℝ => Complex.exp (c*t) * c) from by fun_prop).intervalIntegrable _ _

lemma cauchy_int (hz : z-ω ≠ 0) (σ Y : ℝ) :
    I/(z-ω) - σ*(∫ t : ℝ in 0..Y, Complex.exp (freq σ ω z*t)) =
      I * Complex.exp (freq σ ω z*Y)/(z-ω) := by
  have he := exp_int (freq σ ω z) Y
  generalize (∫ t : ℝ in 0..Y, Complex.exp (freq σ ω z*t)) = u at *
  generalize Complex.exp (freq σ ω z*Y) = v at *
  unfold freq at he
  field_simp
  linear_combination I * he - (u*σ*(z-ω)) * Complex.I_sq

lemma Rule.pole_error (q : Rule L n) (hs : |σ| = 1) (hy : σ*z.im = 100000)
    (hl : 1 ≤ ‖z-ω‖) (hu : ‖z-ω‖ ≤ 10^7*L^2) :
    ‖I/(z-ω) - σ * q.kernel (freq σ ω z)‖ ≤ 2 * Real.exp (-10000*L) := by
  have hn := norm_pos_iff.mp (one_pos.trans_le hl)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((σ:ℂ) * ∫ t : ℝ in 0..L/10, Complex.exp (freq σ ω z*t)) _).trans ?_
  rw [two_mul,cauchy_int hn,norm_div,norm_mul,Complex.norm_I,one_mul,exp_freq_norm,hy,
    show -(100000:ℝ)*(L/10) = -10000*L by ring,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,hs,one_mul]
  exact add_le_add (div_le_self (Real.exp_nonneg _) hl)
    (q.approx _ (by rw [freq_norm hs]; exact hu))

end MMSE.Inverse.Local
