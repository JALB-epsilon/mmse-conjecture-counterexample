import ResidueCheck

/-! # Absolute values on a unit interval in the residue calculation

This extends the point estimate of ResidueCheck to an integral estimate.
The scaled logarithm calculation uses the same frequency boxes.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin.ResidueWindow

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


variable {z : Param → ℝ}

private lemma ratio (hz : ∀ p : Param, z p ∈ Icc p.1 (p.1+1)) :
    Tendsto (fun p => z p / p.1) (frame B T) (𝓝 1) := by
  have ht := (frame_N (B:=B) (T:=T)).const_div_atTop (1:ℝ)
  have hu := ht.const_add 1
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [frame_pos] with p h
    exact (one_le_div h).mpr (hz p).1
  · filter_upwards [frame_pos] with p h
    rw [div_le_iff₀ h,add_mul,one_mul,div_mul_cancel₀ _ h.ne']
    exact (hz p).2

private lemma shifted_level (hz : ∀ p : Param, z p ∈ Icc p.1 (p.1+1)) :
    Tendsto (fun p => level p.1 (z p) / p.1) (frame B T) (𝓝 2) := by
  have ht := (ratio (B:=B) (T:=T) hz).const_add 1
  have hl := ht.sub (frame_N.const_div_atTop (Real.log 2))
  norm_num at ht hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht ?_ ?_
  · filter_upwards [frame_pos] with p hp
    have h := Real.log_le_log (show 0 < Real.exp (z p) / 2 by positivity)
      (show Real.exp (z p) / 2 ≤ Real.cosh (z p) by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(z p))])
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at h
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp,add_mul,one_mul,
        div_mul_cancel₀ _ hp.ne',level]
    linarith
  · filter_upwards [frame_pos] with p hp
    have h := level_le p.1 (z p)
    rw [abs_of_pos (hp.trans_le (hz p).1)] at h
    rw [div_le_iff₀ hp,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    exact h

private lemma shifted_tanh (hz : ∀ p : Param, z p ∈ Icc p.1 (p.1+1)) :
    Tendsto (fun p => Real.tanh (z p)) (frame B T) (𝓝 1) := by
  have ht : Tendsto z (frame B T) atTop := tendsto_atTop_mono (fun p => (hz p).1) frame_N
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).div_atTop
    (Real.tendsto_exp_atTop.comp ht)
  have he := (h.const_sub 1).div (h.const_add 1) (by norm_num)
  norm_num at he
  apply he.congr'
  filter_upwards with p
  simp only [Real.tanh_eq,Pi.div_apply]
  have hp := Real.exp_pos (z p)
  have hm := Real.exp_pos (-(z p))
  field_simp

private lemma shifted_gaussian (hz : ∀ p : Param, z p ∈ Icc p.1 (p.1+1)) :
    Tendsto (fun p : Param =>
      Real.log ‖Complex.exp (-(z p:ℂ)^2 / (2 * point (level p.1 (z p))))‖ / p.1)
      (frame B T) (𝓝 (-1 / 8)) := by
  have hs := (scaled_point (shifted_level (B:=B) (T:=T) hz)).const_mul 2
  have hu := (((ratio (B:=B) (T:=T) hz).ofReal.pow 2).neg).div hs (by norm_num)
  have h := (Complex.continuous_re.tendsto _).comp hu
  norm_num at h ⊢
  apply h.congr'
  filter_upwards [frame_pos] with p hn
  simp only [Function.comp_apply,Pi.div_apply]
  rw [Complex.norm_exp,Real.log_exp,← Complex.div_ofReal_re]
  congr 1
  have hp := point_ne (level p.1 (z p))
  have hN := Complex.ofReal_ne_zero.mpr hn.ne'
  field_simp

private lemma shifted_rate (hz : ∀ p : Param, z p ∈ Icc p.1 (p.1+1)) :
    Tendsto (fun p : Param => Real.log ‖rawRes p.1 p.2 (z p)‖ / p.1)
      (frame B T) (𝓝 (-5 / 8)) := by
  have ht : Tendsto (fun p : Param => (Real.tanh (z p) : ℂ)^2) (frame B T) (𝓝 1) := by
    simpa using ((shifted_tanh (B:=B) (T:=T) hz).ofReal.pow 2)
  have hh := (ht.norm.log (by norm_num)).div_atTop frame_N
  have hl := ((scaled_power (by norm_num : (0:ℝ) < 2) (shifted_level hz)).add
    (shifted_gaussian hz)).add hh
  rw [show (-1:ℝ)/2 + -1/8 + 0 = -5/8 by norm_num] at hl
  apply hl.congr'
  filter_upwards [ht.eventually_ne one_ne_zero] with p hn
  have hp : point (level p.1 (z p)) ^ expo p.2 ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (point_ne _))
  rw [rawRes, num, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (mul_ne_zero hp (Complex.exp_ne_zero _))) (norm_ne_zero_iff.mpr hn),
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]
  ring


/-- Uniformity over all points of the interval, as well as the frequency box. -/
theorem window_bounds {l u : ℝ} (hl : l < -5/8) (hu : -5/8 < u) :
    ∀ᶠ p in frame B T, ∀ x ∈ Icc p.1 (p.1+1),
      Real.exp (l*p.1) ≤ ‖rawRes p.1 p.2 x‖ ∧ ‖rawRes p.1 p.2 x‖ ≤ Real.exp (u*p.1) := by
  classical
  let P (p : Param) x := Real.exp (l*p.1) ≤ ‖rawRes p.1 p.2 x‖ ∧
    ‖rawRes p.1 p.2 x‖ ≤ Real.exp (u*p.1)
  have sel (p : Param) : ∃ x ∈ Icc p.1 (p.1+1), P p x → ∀ y ∈ Icc p.1 (p.1+1), P p y := by
    by_cases h : ∀ y ∈ Icc p.1 (p.1+1), P p y
    · exact ⟨p.1,⟨le_rfl,by linarith⟩,fun _ => h⟩
    push Not at h
    obtain ⟨x,hx,h⟩ := h
    exact ⟨x,hx,fun he => (h he).elim⟩
  choose x hx he using sel
  have hr := shifted_rate (B:=B) (T:=T) hx
  filter_upwards [frame_pos,hr.eventually (Ioo_mem_nhds hl hu),
    hr.eventually_ne (by norm_num : (-5:ℝ)/8 ≠ 0)] with p hp h hne
  have hn : 0 < ‖rawRes p.1 p.2 (x p)‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h0
    apply hne
    rw [← h0,Real.log_zero,zero_div]
  apply he
  exact ⟨((Real.lt_log_iff_exp_lt hn).mp ((lt_div_iff₀ hp).mp h.1)).le,
    ((Real.log_lt_iff_lt_exp hn).mp ((div_lt_iff₀ hp).mp h.2)).le⟩

def magnitude (p : Param) : ℝ := ∫ z in Icc p.1 (p.1+1), ‖rawRes p.1 p.2 z‖

private lemma magnitude_bounds {l u : ℝ} (hl : l < -5/8) (hu : -5/8 < u) :
    ∀ᶠ p in frame B T, Real.exp (l*p.1) ≤ magnitude p ∧ magnitude p ≤ Real.exp (u*p.1) := by
  have he := (ResidueCheck.integral_rate (B:=B) (T:=T)).eventually_ne
    (by norm_num : (-1:ℝ) ≠ 0)
  filter_upwards [window_bounds hl hu,he] with p h hne
  have hi : Integrable (rawRes p.1 p.2) := by
    by_contra hn
    apply hne
    rw [integral_undef hn,norm_zero,Real.log_zero,zero_div]
  let S := Icc p.1 (p.1+1)
  have hc (c : ℝ) : IntegrableOn (fun _ => c) S volume :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have hv (c : ℝ) : ∫ _ in S, c = c := by
    rw [setIntegral_const,Real.volume_real_Icc,add_sub_cancel_left,max_eq_left zero_le_one,
      one_smul]
  constructor
  · exact (hv _).symm.trans_le (setIntegral_mono_on (hc _) hi.norm.integrableOn
      measurableSet_Icc (fun x hx => (h x hx).1))
  · exact (setIntegral_mono_on hi.norm.integrableOn (hc _) measurableSet_Icc
      (fun x hx => (h x hx).2)).trans_eq (hv _)

/-- The integral of the magnitude on [N,N+1] has log rate -5/8. -/
theorem magnitude_rate :
    Tendsto (fun p => Real.log (magnitude p) / p.1) (frame B T) (𝓝 (-5/8)) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨c,hlc,hc⟩ := exists_between hl
    filter_upwards [frame_pos,magnitude_bounds hc (by norm_num : (-5:ℝ)/8 < 0)] with p hp h
    apply hlc.trans_le
    apply (le_div_iff₀ hp).mpr
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h.1)).mpr h.1
  · intro u hu
    obtain ⟨c,hc,hcu⟩ := exists_between hu
    filter_upwards [frame_pos,magnitude_bounds (by norm_num : (-1:ℝ) < -5/8) hc] with p hp h
    apply lt_of_le_of_lt _ hcu
    apply (div_le_iff₀ hp).mpr
    exact (Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le h.1)).mpr h.2

/-- The exponential loss from taking absolute values even on a unit interval. -/
theorem cancellation_rate :
    Tendsto (fun p => Real.log (magnitude p / ‖∫ z, rawRes p.1 p.2 z‖) / p.1)
      (frame B T) (𝓝 (3/8)) := by
  have hi := ResidueCheck.integral_rate (B:=B) (T:=T)
  have hm := magnitude_rate (B:=B) (T:=T)
  have hd := hm.sub hi
  rw [show (-5:ℝ)/8 - -1 = 3/8 by norm_num] at hd
  apply hd.congr'
  filter_upwards [hm.eventually_ne (by norm_num : (-5:ℝ)/8 ≠ 0),
    hi.eventually_ne (by norm_num : (-1:ℝ) ≠ 0)] with p h₁ h₂
  have ha : magnitude p ≠ 0 := by
    intro h
    apply h₁
    rw [h,Real.log_zero,zero_div]
  have hb : ‖∫ z, rawRes p.1 p.2 z‖ ≠ 0 := by
    intro h
    apply h₂
    rw [h,Real.log_zero,zero_div]
  rw [Real.log_div ha hb,sub_div]

#print axioms window_bounds
#print axioms magnitude_rate
#print axioms cancellation_rate
end MMSE.Inverse.Mellin.ResidueWindow
