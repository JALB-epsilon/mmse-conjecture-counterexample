import UMAsymptotic

/-!
Pointwise and integrated exponential rates in Section 5.3 of the MMSE paper.
The variable p comprises N and the complex frequency. The filter frame B T
keeps the imaginary part and the real frequency offset in fixed bounded windows.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin.ResidueCheck

variable {B T : ℝ}

private lemma scaled_log :
    Tendsto (fun p : Param => Real.log p.1 / p.1) (frame B T) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp frame_N

private lemma scaled_omega :
    Tendsto (fun p : Param => p.2.re / p.1 ^ 2) (frame B T) (𝓝 (1 / π)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (frame_sq.const_div_atTop T)
  filter_upwards [frame_pos, frame_box] with p hn hb
  rw [Real.norm_eq_abs, show p.2.re / p.1 ^ 2 - 1 / π =
    (p.2.re - p.1 ^ 2 / π) / p.1 ^ 2 by field_simp, abs_div, abs_of_nonneg (sq_nonneg p.1)]
  exact div_le_div_of_nonneg_right hb.1 (sq_nonneg _)

private lemma scaled_level :
    Tendsto (fun p : Param => level p.1 p.1 / p.1) (frame B T) (𝓝 2) := by
  have h := ((frame_N (B:=B) (T:=T)).const_div_atTop (Real.log 2)).const_sub 2
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [frame_pos] with p hp
    have hl := Real.log_le_log (show 0 < Real.exp p.1 / 2 by positivity)
      (show Real.exp p.1 / 2 ≤ Real.cosh p.1 by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-p.1)])
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp, level]
    linarith
  · filter_upwards [frame_pos] with p hp
    have hu := level_le p.1 p.1
    rw [abs_of_pos hp] at hu
    rw [div_le_iff₀ hp]
    linarith

private lemma scaled_tanh :
    Tendsto (fun p : Param => Real.tanh p.1) (frame B T) (𝓝 1) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (frame_N (B:=B) (T:=T))).div_atTop
    (Real.tendsto_exp_atTop.comp frame_N)
  have he := (h.const_sub 1).div (h.const_add 1) (by norm_num)
  norm_num at he
  apply he.congr'
  filter_upwards with p
  simp only [Real.tanh_eq, Pi.div_apply]
  have hp := Real.exp_pos p.1
  have hm := Real.exp_pos (-p.1)
  field_simp

private lemma point_ne (A : ℝ) : point A ≠ 0 := by
  rw [point_eq]
  exact mul_ne_zero (by norm_num) (offset_ne _)

private lemma scaled_point {A : Param → ℝ} {c : ℝ}
    (ha : Tendsto (fun p => A p / p.1) (frame B T) (𝓝 c)) :
    Tendsto (fun p => point (A p) / (p.1 : ℂ)) (frame B T) (𝓝 (2 * (c : ℂ))) := by
  have hi : Tendsto (fun p : Param => (p.1:ℂ)⁻¹) (frame B T) (𝓝 0) := by
    simpa only [Pi.inv_apply, Complex.ofReal_inv, Complex.ofReal_zero]
      using ((frame_N (B:=B) (T:=T)).inv_tendsto_atTop).ofReal
  have ht := (ha.ofReal.sub (hi.const_mul ((π : ℂ) * Complex.I))).const_mul 2
  rw [mul_zero, sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun p => by
    dsimp only
    rw [point_eq, Complex.ofReal_div]; ring)

private lemma scaled_angle {A : Param → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : Tendsto (fun p => A p / p.1) (frame B T) (𝓝 c)) :
    Tendsto (fun p => p.1 * (point (A p)).arg) (frame B T) (𝓝 (-π / c)) := by
  have hpos : ∀ᶠ p in frame B T, 0 < A p := by
    filter_upwards [ha.eventually (lt_mem_nhds hc), frame_pos] with p h hn
    exact (div_pos_iff_of_pos_right hn).mp h
  have hr : Tendsto (fun p => -π / (A p / p.1)) (frame B T) (𝓝 (-π / c)) :=
    tendsto_const_nhds.div ha hc.ne'
  have hq : Tendsto (fun p => -π / A p) (frame B T) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hr.div_atTop frame_N).congr' ?_, ?_⟩
    · filter_upwards [frame_pos] with p hn
      rw [div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ hn.ne']
    · filter_upwards [hpos] with p hp
      exact div_ne_zero (neg_ne_zero.mpr Real.pi_pos.ne') hp.ne'
  have hs : Tendsto (fun x => x⁻¹ * Real.arctan x) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    simpa using (Real.hasDerivAt_arctan 0).tendsto_slope_zero
  have ht := hr.mul (hs.comp hq)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [hpos, frame_pos] with p hp hn
  have hh := abs_lt.mp ((Complex.abs_arg_lt_pi_div_two_iff (z:=point (A p))).mpr
    (.inl (by rw [point, line_re]; positivity)))
  have he := Real.arctan_tan hh.1 hh.2
  rw [Complex.tan_arg, show (point (A p)).im / (point (A p)).re = -π / A p by
    rw [point, line_re, line_im]; ring] at he
  simp only [Function.comp_apply, he]
  field_simp

private lemma scaled_power {A : Param → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : Tendsto (fun p => A p / p.1) (frame B T) (𝓝 c)) :
    Tendsto (fun p => Real.log ‖point (A p) ^ expo p.2‖ / p.1)
      (frame B T) (𝓝 (-1 / c)) := by
  have hl : Tendsto (fun p => Real.log ‖point (A p)‖ / p.1) (frame B T) (𝓝 0) := by
    have h₀ : (2:ℂ) * (c:ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hc.ne')
    have h := (((scaled_point ha).norm.log (norm_ne_zero_iff.mpr h₀)).div_atTop
      frame_N).add scaled_log
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [frame_pos] with p hn
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
      Real.log_div (norm_ne_zero_iff.mpr (point_ne _)) hn.ne']
    ring
  have hr : Tendsto (fun p => Real.log ‖point (A p)‖ / p.1 * (p.2.im - 1/2))
      (frame B T) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have hu := hl.abs.mul_const (B+1)
    rw [abs_zero, zero_mul] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
    filter_upwards [frame_box] with p h
    simp only [Function.comp_apply, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h.2).1], by linarith [(abs_le.mp h.2).2]⟩
  have ht := hr.add (scaled_omega.mul (scaled_angle hc ha))
  rw [zero_add, show (1:ℝ) / π * (-π / c) = -1 / c by field_simp] at ht
  apply ht.congr'
  filter_upwards [frame_pos] with p hn
  rw [cpow_norm (point_ne _), Real.log_exp]
  field_simp

private lemma scaled_gaussian :
    Tendsto (fun p : Param =>
      Real.log ‖Complex.exp (-(p.1:ℂ)^2 / (2 * point (level p.1 p.1)))‖ / p.1)
      (frame B T) (𝓝 (-1 / 8)) := by
  have hs := (scaled_point (scaled_level (B:=B) (T:=T))).const_mul 2
  have ht : Tendsto (fun p : Param =>
      -1 / (2 * (point (level p.1 p.1) / (p.1:ℂ)))) (frame B T) (𝓝 ((-1:ℂ)/8)) := by
    have h := (tendsto_const_nhds (x:=(-1:ℂ))).div hs (by norm_num)
    rw [show (2:ℂ) * (2 * ((2:ℝ):ℂ)) = 8 by norm_num] at h
    exact h
  have h := (Complex.continuous_re.tendsto _).comp ht
  norm_num at h ⊢
  apply h.congr'
  filter_upwards [frame_pos] with p hn
  simp only [Function.comp_apply]
  rw [Complex.norm_exp, Real.log_exp, ← Complex.div_ofReal_re]
  congr 1
  have hp := point_ne (level p.1 p.1)
  have hN := Complex.ofReal_ne_zero.mpr hn.ne'
  field_simp

/-- The integrand in (5.2) vanishes at the origin. -/
theorem at_zero (N : ℝ) (ζ : ℂ) : rawRes N ζ 0 = 0 := by
  simp [rawRes, num, Real.tanh_zero]

/-- Its log magnitude at z = N, divided by N, uniformly on the frequency boxes. -/
theorem point_rate :
    Tendsto (fun p : Param => Real.log ‖rawRes p.1 p.2 p.1‖ / p.1)
      (frame B T) (𝓝 (-5 / 8)) := by
  have ht : Tendsto (fun p : Param => (Real.tanh p.1 : ℂ)^2) (frame B T) (𝓝 1) := by
    simpa using ((scaled_tanh (B:=B) (T:=T)).ofReal.pow 2)
  have hh := (ht.norm.log (by norm_num)).div_atTop frame_N
  have hl := ((scaled_power (by norm_num : (0:ℝ) < 2) scaled_level).add
    scaled_gaussian).add hh
  rw [show (-1:ℝ)/2 + -1/8 + 0 = -5/8 by norm_num] at hl
  apply hl.congr'
  filter_upwards [ht.eventually_ne one_ne_zero] with p hn
  have hp : point (level p.1 p.1) ^ expo p.2 ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (point_ne _))
  rw [rawRes, num, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (mul_ne_zero hp (Complex.exp_ne_zero _))) (norm_ne_zero_iff.mpr hn),
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]
  ring

private lemma scaled_lead :
    Tendsto (fun p : Param => Real.log ‖lead p.1 p.2‖ / p.1) (frame B T) (𝓝 (-1)) := by
  have hi : Tendsto (fun p : Param => p.1 / p.1) (frame B T) (𝓝 1) :=
    tendsto_const_nhds.congr' (frame_pos.mono fun _ hn => (div_self hn.ne').symm)
  have ht := scaled_power (A:=Prod.fst) one_pos hi
  rw [div_one] at ht
  exact ht.congr' (Eventually.of_forall fun p => by
    dsimp only [lead]
    rw [pole_zero, point_eq]; rfl)

private lemma scaled_normal :
    Tendsto (fun p : Param => Real.log ‖normal p.1 p.2‖ / p.1) (frame B T) (𝓝 1) := by
  have h := ((scaled_log (B:=B) (T:=T)).add (scaled_log.div_const 2)).sub scaled_lead
  rw [zero_div, zero_add, zero_sub, neg_neg] at h
  apply h.congr'
  filter_upwards [frame_pos] with p hp
  rw [normal, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (Real.sqrt_pos.mpr hp),
    Real.log_div (by positivity) (norm_ne_zero_iff.mpr (lead_ne _ _)),
    Real.log_mul hp.ne' (by positivity), Real.log_sqrt hp.le]
  ring

private def J (p : Param) := ∫ z, rawRes p.1 p.2 z

private lemma small_shift :
    Tendsto (fun p => normal p.1 p.2 *
      (tail p.1 p.2 (logistic p.1) - 4 * π * Complex.I * J p)) (frame B T) (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*(B+1)+1)
  have hm := (decay_tends_zero (k+2) |shiftCost B| (by norm_num : (0:ℝ) < 6/100)).comp
    (frame_N (B:=B) (T:=T))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm
  filter_upwards [frame_window,frame_normal hk] with p hw hn
  rw [norm_mul]
  have hp := hw.pos
  refine (mul_le_mul hn (hw.tail_error hw.rawRes_int) (norm_nonneg _) (by positivity)).trans ?_
  simp only [Function.comp_apply]
  calc
    _ = shiftCost B * p.1^(k+2) * (Real.exp p.1 * Real.exp (-(106/100)*p.1)) := by ring
    _ ≤ _ := by
      rw [← Real.exp_add,show p.1 + -(106/100)*p.1 = -(6/100*p.1) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (Real.exp_nonneg _)

private lemma normalized_integral :
    Tendsto (fun p => normal p.1 p.2 * (4 * π * Complex.I * J p))
      (frame B T) (𝓝 (8 * π * Complex.I * amplitude)) := by
  have hh := (MMSE.Inverse.Mellin.asymptotic (B:=B) (T:=T)).sub small_shift
  rw [sub_zero] at hh
  exact hh.congr' (Eventually.of_forall fun _ => by ring)

/-- The real-axis residue integral in (5.2) has exponent -1. -/
theorem integral_rate :
    Tendsto (fun p : Param => Real.log ‖∫ z, rawRes p.1 p.2 z‖ / p.1)
      (frame B T) (𝓝 (-1)) := by
  have ha := normalized_integral (B:=B) (T:=T)
  have hc : (4:ℂ) * π * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have h := (((ha.norm.log (norm_ne_zero_iff.mpr asymptotic_ne)).div_atTop frame_N).sub
     scaled_normal).sub (frame_N.const_div_atTop (Real.log ‖(4:ℂ) * π * Complex.I‖))
  rw [zero_sub, sub_zero] at h
  apply h.congr'
  filter_upwards [ha.eventually_ne asymptotic_ne] with p hp
  obtain ⟨hn,hr⟩ := mul_ne_zero_iff.mp hp
  have hj := (mul_ne_zero_iff.mp hr).2
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hr), norm_mul,
     Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hj)]
  unfold J
  ring

/-- The logarithm of the point-to-integral ratio has rate 3/8. -/
theorem comparison :
    Tendsto (fun p : Param =>
      Real.log (‖rawRes p.1 p.2 p.1‖ / ‖∫ z, rawRes p.1 p.2 z‖) / p.1)
      (frame B T) (𝓝 (3 / 8)) := by
  have h := (point_rate (B:=B) (T:=T)).sub integral_rate
  rw [show (-5:ℝ)/8 - -1 = 3/8 by norm_num] at h
  apply h.congr'
  have hneg := (point_rate (B:=B) (T:=T)).eventually_ne (by norm_num : (-5:ℝ) / 8 ≠ 0)
  have hi := (integral_rate (B:=B) (T:=T)).eventually_ne (by norm_num : (-1:ℝ) ≠ 0)
  filter_upwards [hneg,hi] with p h₁ h₂
  have a : ‖rawRes p.1 p.2 p.1‖ ≠ 0 := by
    intro he; apply h₁; rw [he, Real.log_zero, zero_div]
  have b : ‖∫ z, rawRes p.1 p.2 z‖ ≠ 0 := by
    intro he; apply h₂; rw [he, Real.log_zero, zero_div]
  rw [Real.log_div a b, sub_div]

/-- An explicit comparison with a positive denominator for every smaller exponent. -/
private lemma gap_in_frame {c : ℝ} (hc : c < 3 / 8) :
    ∀ᶠ p : Param in frame B T,
      0 < ‖∫ z, rawRes p.1 p.2 z‖ ∧
      Real.exp (c * p.1) * ‖∫ z, rawRes p.1 p.2 z‖ < ‖rawRes p.1 p.2 p.1‖ := by
  have h := (comparison (B:=B) (T:=T)).eventually (lt_mem_nhds hc)
  have hf := (point_rate (B:=B) (T:=T)).eventually_ne (by norm_num : (-5:ℝ) / 8 ≠ 0)
  have hi := (integral_rate (B:=B) (T:=T)).eventually_ne (by norm_num : (-1:ℝ) ≠ 0)
  filter_upwards [frame_pos,h,hf,hi] with p hp hcmp h₁ h₂
  have hfp : 0 < ‖rawRes p.1 p.2 p.1‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro he
    apply h₁
    rw [← he, Real.log_zero, zero_div]
  have hip : 0 < ‖∫ z, rawRes p.1 p.2 z‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro he
    apply h₂
    rw [← he, Real.log_zero, zero_div]
  exact ⟨hip, (lt_div_iff₀ hip).mp ((Real.lt_log_iff_exp_lt (div_pos hfp hip)).mp
    ((lt_div_iff₀ hp).mp hcmp))⟩

/-- The same comparison for every frequency in the moving rectangle at all large N. -/
theorem eventual_gap (B T : ℝ) {c : ℝ} (hc : c < 3 / 8) :
    ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.re - N^2/π| ≤ T → |ζ.im| ≤ B →
      0 < ‖∫ z, rawRes N ζ z‖ ∧
      Real.exp (c * N) * ‖∫ z, rawRes N ζ z‖ < ‖rawRes N ζ N‖ :=
  frame_out (gap_in_frame (B:=B) (T:=T) hc)

#print axioms at_zero
#print axioms point_rate
#print axioms integral_rate
#print axioms comparison
#print axioms eventual_gap
end MMSE.Inverse.Mellin.ResidueCheck
