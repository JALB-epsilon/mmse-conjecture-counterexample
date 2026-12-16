import UECauchy

/-! # Gaussian decay on a complex disk in the site coordinate -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.Cloud

namespace LocalEstimate

/-- The two means are held fixed while continuing the scaled input site. -/
def test (z p q : ℂ) (v : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(z * ((v:ℂ)-w)^2 / 2)) * (w-p) * (w-q)

def diskCost : ℝ := 32 * 1001^2 * Real.exp 10

lemma diskCost_pos : 0 < diskCost := by unfold diskCost; positivity

variable {z p q w s : ℂ} {A v r d a u y : ℝ}

lemma test_diff (z p q : ℂ) (v : ℝ) : Differentiable ℂ (test z p q v) := by
  unfold test
  fun_prop

private lemma gaussian_le (hz : ‖z‖ = 1) (hz' : 1/2 ≤ z.re) (v : ℝ) (hw : ‖w‖ ≤ 2) :
    ‖Complex.exp (-(z * ((v:ℂ)-w)^2 / 2))‖ ≤ Real.exp (10 - v^2/8) := by
  rw [Complex.norm_exp,Real.exp_le_exp]
  rw [show -(z * ((v:ℂ)-w)^2 / 2) =
    -(z * (v:ℂ)^2 / 2) + z*w*(v:ℂ) + -(z*w^2/2) by ring,
    Complex.add_re,Complex.add_re]
  have h₁ : (-(z * (v:ℂ)^2 / 2)).re ≤ -v^2 / 4 := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.neg_re,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_right hz' (sq_nonneg v)]
  have h₂ : (z*w*(v:ℂ)).re ≤ 2 * |v| := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have h₃ : (-(z*w^2/2)).re ≤ 2 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg,norm_div,norm_mul,hz,one_mul,norm_pow]
    norm_num
    nlinarith [norm_nonneg w]
  nlinarith [sq_nonneg (|v|-8),sq_abs v]

private lemma factor_le (hA : 16 ≤ A) (hp : ‖p‖ ≤ 1000*A^2*(2+|v|) + |v|)
    (hw : ‖w‖ ≤ 2) : ‖w-p‖ ≤ 1001*A^2*(2+|v|) := by
  refine (norm_sub_le ..).trans ((add_le_add hw hp).trans ?_)
  have h : 1 ≤ A^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2+|v| by positivity)]

private lemma decay_le (v : ℝ) :
    Real.exp (10-v^2/8) * (2+|v|)^2 ≤ 32 * Real.exp 10 * Real.exp (-(1/16)*v^2) := by
  have h : (2+|v|)^2 ≤ 32 * Real.exp (v^2/16) := by
    nlinarith [sq_abs v,sq_nonneg (|v|-2),Real.add_one_le_exp (v^2/16)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
  congr 2
  ring

lemma test_le (hA : 16 ≤ A) (hz : ‖z‖ = 1) (hz' : 1/2 ≤ z.re)
    (hp : ‖p‖ ≤ 1000*A^2*(2+|v|) + |v|) (hq : ‖q‖ ≤ 1000*A^2*(2+|v|) + |v|)
    (w : ℂ) (hw : ‖w‖ ≤ 2) :
    ‖test z p q v w‖ ≤ diskCost * A^4 * Real.exp (-(1/16)*v^2) := by
  rw [test,norm_mul,norm_mul]
  calc
    _ ≤ Real.exp (10-v^2/8) * (1001*A^2*(2+|v|)) * (1001*A^2*(2+|v|)) :=
      mul_le_mul (mul_le_mul (gaussian_le hz hz' v hw) (factor_le hA hp hw)
        (norm_nonneg _) (Real.exp_nonneg _)) (factor_le hA hq hw) (norm_nonneg _) (by positivity)
    _ = (1001^2*A^4)*(Real.exp (10-v^2/8) * (2+|v|)^2) := by ring
    _ ≤ (1001^2*A^4)*(32*Real.exp 10*Real.exp (-(1/16)*v^2)) :=
      mul_le_mul_of_nonneg_left (decay_le v) (by positivity)
    _ = _ := by unfold diskCost; ring

lemma rescaled_sector (hr : 0 < r) (he : r^2 = ‖s‖) (hs : ‖s‖ ≤ 2*s.re) :
    ‖s / (r:ℂ)^2‖ = 1 ∧ 1/2 ≤ (s / (r:ℂ)^2).re := by
  rw [← Complex.ofReal_pow,norm_div,Complex.norm_of_nonneg (sq_nonneg r),
    Complex.div_ofReal_re]
  constructor
  · rw [← he,div_self (by positivity)]
  · rw [le_div_iff₀ (by positivity),he]
    linarith

lemma rescaled_mean (hr : 0 ≤ r) (hr' : √s.re ≤ r) (hd : r*d ≤ 1) (hu : |u-a| ≤ d)
    (hp : r * ‖p-(y:ℂ)‖ ≤ 1000*A^2*(1+√s.re*|y-u|)) :
    ‖(r:ℂ)*(p-(a:ℂ))‖ ≤ 1000*A^2*(2+|r*(y-a)|) + |r*(y-a)| := by
  have h : √s.re * |y-u| ≤ r*|y-a| + 1 := by
    calc
      _ ≤ r*|y-u| := mul_le_mul_of_nonneg_right hr' (abs_nonneg _)
      _ ≤ r*(|y-a|+|u-a|) := by
        apply mul_le_mul_of_nonneg_left _ hr
        rw [show y-u = (y-a)-(u-a) by ring]
        exact abs_sub _ _
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hu hr).trans hd)
  rw [norm_mul,Complex.norm_of_nonneg hr,abs_mul,abs_of_nonneg hr]
  have ht := norm_sub_le (p-(y:ℂ)) ((a:ℂ)-(y:ℂ))
  rw [sub_sub_sub_cancel_right,norm_sub_rev (a:ℂ),← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at ht
  refine (mul_le_mul_of_nonneg_left ht hr).trans ?_
  rw [mul_add]
  exact add_le_add (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) le_rfl

lemma test_atom (s p q : ℂ) (a y u : ℝ) (hr : 0 < r) :
    test (s/(r:ℂ)^2) ((r:ℂ)*(p-a)) ((r:ℂ)*(q-a)) (r*(y-a)) ((r*(u-a):ℝ):ℂ) =
      (r:ℂ)^2 * (ek s y u * ((u:ℂ)-p) * ((u:ℂ)-q)) := by
  unfold test ek
  push_cast
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [show s/(r:ℂ)^2 * ((r:ℂ)*((y:ℂ)-a) - (r:ℂ)*((u:ℂ)-a))^2 =
      s * ((y:ℂ)-u)^2 by field_simp; ring]
  ring

end LocalEstimate
end MMSE.Inverse.Cloud
