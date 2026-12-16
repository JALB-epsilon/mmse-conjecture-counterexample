import UMFrame

/-! # Polynomial cost of the normalization beyond the exponential factor -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N B T : ℝ} {ζ : ℂ} {k : ℕ}

lemma zero_angle (hN : 0 < N) : -π/N ≤ (pole N 0).arg := by
  have hp := pole_zero_pos hN
  have hi : (pole N 0).im = -2*π := by rw [pole_im,L_zero,Complex.zero_im]; ring
  have hr : (pole N 0).re = 2*N := by rw [pole_re,L_zero,Complex.zero_re,add_zero]
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hp))
  have ht := Real.le_tan (x:=-(pole N 0).arg)
    (neg_nonneg.mpr (Complex.arg_neg_iff.mpr (by rw [hi]; linarith [Real.pi_pos])).le)
    (by linarith)
  rw [Real.tan_neg,Complex.tan_arg,hi,hr] at ht
  refine le_trans (show -π/N = (-2*π)/(2*N) by ring).le ?_
  exact neg_le_neg_iff.mp ht

lemma Window.angle_lower (h : Window B N ζ)
    (ht : |ζ.re-N^2/π| ≤ T) (hn : π*T ≤ N) :
    -N-1 ≤ ζ.re * (pole N 0).arg := by
  have he := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp ht).1 Real.pi_pos.le
  rw [mul_sub,mul_div_cancel₀ _ Real.pi_pos.ne'] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (zero_angle h.pos) h.omega.le)
  rw [← mul_div_assoc,le_div_iff₀ h.pos]
  linarith

lemma Window.zero_norm (h : Window B N ζ) :
    1 ≤ ‖pole N 0‖ ∧ ‖pole N 0‖ ≤ N^2 := by
  have hi : (pole N 0).im = -2*π := by rw [pole_im,L_zero,Complex.zero_im]; ring
  have hr : (pole N 0).re = 2*N := by rw [pole_re,L_zero,Complex.zero_re,add_zero]
  constructor
  · exact le_trans (by linarith [h.large]) (Complex.re_le_norm _)
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (pole_zero_pos h.pos),hr,hi,abs_of_neg (by linarith [Real.pi_pos])]
    nlinarith [h.large,Real.pi_lt_four]

lemma Window.log_lower (h : Window B N ζ) (hk : 2*(B+1)+1 ≤ (k:ℝ))
    (hl : 1 ≤ Real.log N) (ht : |ζ.re-N^2/π| ≤ T) (hn : π*T ≤ N) :
    -(N + k*Real.log N) ≤ Real.log ‖pole N 0‖ * (ζ.im-1/2) + ζ.re * (pole N 0).arg := by
  have hb : 0 ≤ B := (abs_nonneg _).trans h.band
  have hu := Real.log_le_log (one_pos.trans_le h.zero_norm.1) h.zero_norm.2
  rw [Real.log_pow] at hu
  norm_num at hu
  have hm : -(2*Real.log N * (B+1)) ≤ Real.log ‖pole N 0‖ * (ζ.im-1/2) := by
    calc
      _ ≤ -(Real.log ‖pole N 0‖ * (B+1)) := neg_le_neg
        (mul_le_mul_of_nonneg_right hu (by positivity))
      _ = Real.log ‖pole N 0‖ * (-(B+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp h.band).1])
        (Real.log_nonneg h.zero_norm.1)
  linarith [h.angle_lower ht hn,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ Real.log N)]

lemma Window.normal_bound (h : Window B N ζ) (hk : 2*(B+1)+1 ≤ (k:ℝ))
    (hl : 1 ≤ Real.log N) (ht : |ζ.re-N^2/π| ≤ T) (hn : π*T ≤ N) :
    ‖normal N ζ‖ ≤ N^(k+2) * Real.exp N := by
  have hp := h.pos
  have hi : ‖lead N ζ‖⁻¹ ≤ Real.exp N * N^k := by
    rw [lead,cpow_norm (pole_zero_ne N),← Real.exp_neg]
    calc
      _ ≤ Real.exp (N + k*Real.log N) := Real.exp_le_exp.mpr
        (by linarith [h.log_lower hk hl ht hn])
      _ = _ := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hp]
  have hs : √N ≤ N := by nlinarith [Real.sq_sqrt hp.le,h.large]
  rw [normal,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (Real.sqrt_nonneg _),
    div_eq_mul_inv]
  calc
    _ ≤ (N*N) * (Real.exp N * N^k) := by gcongr
    _ = _ := by rw [pow_add]; ring

lemma frame_normal (hk : 2*(B+1)+1 ≤ (k:ℝ)) :
    ∀ᶠ p in frame B T, ‖normal p.1 p.2‖ ≤ p.1^(k+2) * Real.exp p.1 := by
  have hl : Tendsto (fun p : Param => Real.log p.1) (frame B T) atTop :=
    Real.tendsto_log_atTop.comp frame_N
  filter_upwards [frame_box,frame_window,hl.eventually (eventually_ge_atTop 1),
    frame_N.eventually (eventually_ge_atTop (π*T))] with p hp hw hlog hn
  exact hw.normal_bound hk hlog hp.1 hn

end MMSE.Inverse.Mellin
