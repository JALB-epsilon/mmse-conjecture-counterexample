import UJFar

/-! # Gaussian and Fourier decay in the half strip -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {z : ℂ} {N B d : ℝ} {ζ : ℂ}

lemma gaussian_re (z p : ℂ) :
    (z^2 / (2*p)).re =
      ((z.re^2 - z.im^2) * p.re + 2*z.re*z.im*p.im) / (2*‖p‖^2) := by
  rw [show z^2 / (2*p) = z^2/p/2 by ring]
  rw [Complex.div_ofNat_re,Complex.div_re,Complex.normSq_eq_norm_sq,
    sq z,Complex.mul_re,Complex.mul_im]
  ring

private lemma main_loss {r s x w : ℝ} (hs : 0 < s) (hx : 199/100*s ≤ x)
    (hw : 0 < w) (hu : w ≤ 201/100*s) :
    24/100*r^2/s ≤ r^2*x/(2*w^2) := by
  have h₁ : 24/100 * (2*w^2) ≤ x*s := by
    have h₂ : w^2 ≤ (201/100*s)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right hx hs.le,sq_nonneg s]
  rw [div_le_div_iff₀ hs (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)]

lemma Far.gaussian (h : Far N z) :
    24/100*z.re^2/(N+z.re) - 1 ≤ (z^2 / (2*pole N z)).re := by
  have hs : 0 < N+z.re := by linarith [h.large,h.pos]
  have hw := one_pos.trans_le h.norm_bound.1
  have hv := main_loss (r:=z.re) hs h.re_bound.1 hw h.norm_bound.2
  have hl : 10000 ≤ (pole N z).re := by linarith [h.re_bound.1,h.large,h.loc,span_lower]
  have hp := Complex.re_le_norm (pole N z)
  have ht : z.im^2 ≤ 49 := by nlinarith [h.depth.1,h.depth.2,span_upper]
  have hb : z.im^2*(pole N z).re ≤ 2*‖pole N z‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_right ht h.pole_pos.le]
  have hy : 0 ≤ 2*z.re*z.im*(pole N z).im := mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by have := h.pos; positivity) h.depth.2)
    (by linarith [h.im_bound.2,Real.pi_pos])
  rw [gaussian_re]
  refine (sub_le_sub hv (le_refl 1)).trans ?_
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,← sub_div,div_le_iff₀ (by positivity)]
  linarith

lemma Window.far_angle (h : Window B N ζ) (hf : Far N z)
    (hd : 0 ≤ d) (hi : (pole N z).im ≤ -(d*π)) :
    ζ.re * (pole N z).arg ≤ -(49/100*d*N^2/(N+z.re)) := by
  have hs : 0 < N+z.re := by linarith [hf.large,hf.pos]
  have hw := one_pos.trans_le hf.norm_bound.1
  have him : (pole N z).im < 0 := by linarith [hf.im_bound.2,Real.pi_pos]
  refine (h.angle him).trans ?_
  rw [← neg_div,div_le_div_iff₀ hw hs]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi h.omega.le) hs.le
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.freq hd) hs.le
  have h₃ := mul_le_mul_of_nonneg_left hf.norm_bound.2 (show 0 ≤ d*N^2 by positivity)
  nlinarith only [h₁,h₂,h₃,mul_nonneg (show 0 ≤ d*N^2 by positivity) hs.le]

end MMSE.Inverse.Mellin
