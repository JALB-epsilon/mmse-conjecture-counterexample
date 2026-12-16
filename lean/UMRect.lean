import UMFubini

/-! # Clockwise rectangles and one simple pole -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

def rect (a b h : ℝ) := Icc a b ×ℂ Icc (-h) 0

def loop (F : ℂ → ℂ) (a b h : ℝ) : ℂ :=
  up F a h + (∫ x in a..b, F (line x 0)) -
    (∫ x in a..b, F (line x (-h))) - up F b h

variable {a b h x t : ℝ} {p : ℂ} {F H : ℂ → ℂ}

lemma loop_zero (hab : a ≤ b) (hh : 0 ≤ h) (hF : DifferentiableOn ℂ F (rect a b h)) :
    loop F a b h = 0 := by
  have hrect : DifferentiableOn ℂ F
      ([[(line a 0).re,(line b (-h)).re]] ×ℂ [[(line a 0).im,(line b (-h)).im]]) := by
    rw [line_re,line_re,line_im,line_im,uIcc_of_le hab,uIcc_of_ge (neg_nonpos.mpr hh)]
    exact hF
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (line a 0)
    (line b (-h)) hrect
  simp only [line_re,line_im,smul_eq_mul,intervalIntegral.integral_symm (-h) 0] at he
  have he' : ((∫ x in a..b, F (line x 0)) - (∫ x in a..b, F (line x (-h))) +
      I * (-(∫ t in -h..0, F (line b t)))) - I * (-(∫ t in -h..0, F (line a t))) = 0 := he
  unfold loop up
  linear_combination he'

lemma ofReal_deriv (x : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
  simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp

lemma line_deriv (x t : ℝ) : HasDerivAt (line x) I t := by
  simpa only [one_mul,line] using ((ofReal_deriv t).mul_const I).const_add (x:ℂ)

private lemma inv_horiz (ht : t ≠ p.im) (a b : ℝ) :
    (∫ x in a..b, (line x t-p)⁻¹) = Complex.log (line b t-p) - Complex.log (line a t-p) := by
  have hn (u : ℝ) : (line u t-p).im ≠ 0 := by
    rw [Complex.sub_im,line_im]; exact sub_ne_zero.mpr ht
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => Complex.log (line x t-p)) (fun x _ => ?_) ?_
  · have hg : HasDerivAt (fun x => line x t - p) 1 x :=
      ((ofReal_deriv x).add_const _).sub_const _
    simpa only [one_div] using hg.clog_real (Complex.mem_slitPlane_iff.mpr (.inr (hn x)))
  · have hc : Continuous (fun x => line x t - p) := by unfold line; fun_prop
    exact (hc.inv₀ (fun u h => hn u (by rw [h,Complex.zero_im]))).intervalIntegrable _ _

private lemma inv_up (hx : p.re < x) (h : ℝ) :
    up (fun z => (z-p)⁻¹) x h =
      Complex.log (line x 0-p) - Complex.log (line x (-h)-p) := by
  have hp (u : ℝ) : 0 < (line x u-p).re := by rw [Complex.sub_re,line_re]; linarith
  unfold up
  erw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => Complex.log (line x t-p)) (fun t _ => ?_) ?_
  · simpa only [div_eq_mul_inv] using ((line_deriv x t).sub_const p).clog_real
      (Complex.mem_slitPlane_iff.mpr (.inl (hp t)))
  · have hc : Continuous (fun t => line x t - p) := by unfold line; fun_prop
    exact ((hc.inv₀ (fun t he => (hp t).ne (by rw [he,Complex.zero_re]))).intervalIntegrable
      _ _).const_mul _

private lemma inv_left (hx : x < p.re) (h : ℝ) :
    up (fun z => (z-p)⁻¹) x h =
      Complex.log (p-line x 0) - Complex.log (p-line x (-h)) := by
  have hp (u : ℝ) : 0 < (p-line x u).re := by rw [Complex.sub_re,line_re]; linarith
  unfold up
  erw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => Complex.log (p-line x t)) (fun t _ => ?_) ?_
  · have he := ((line_deriv x t).const_sub p).clog_real
      (Complex.mem_slitPlane_iff.mpr (.inl (hp t)))
    rw [div_eq_mul_inv,← neg_sub (line x t) p,inv_neg,neg_mul_neg] at he
    exact he
  · have hc : Continuous (fun t => line x t - p) := by unfold line; fun_prop
    refine ((hc.inv₀ ?_).intervalIntegrable _ _).const_mul _
    intro t he
    exact (hp t).ne (by rw [sub_eq_zero.mp he,sub_self,Complex.zero_re])

private lemma log_neg_above {z : ℂ} (h : 0 < z.im) :
    Complex.log (-z) = Complex.log z - π * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]

private lemma log_neg_below {z : ℂ} (h : z.im < 0) :
    Complex.log (-z) = Complex.log z + π * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg h]

lemma loop_inv (ha : a < p.re) (hb : p.re < b) (hl : -h < p.im) (hu : p.im < 0) :
    loop (fun z => (z-p)⁻¹) a b h = -2 * π * I := by
  have h₁ : 0 < (line a 0-p).im := by rw [Complex.sub_im,line_im]; linarith
  have h₂ : (line a (-h)-p).im < 0 := by rw [Complex.sub_im,line_im]; linarith
  rw [loop,inv_left ha,inv_up hb,inv_horiz hu.ne',inv_horiz hl.ne,
    ← neg_sub (line a 0) p,← neg_sub (line a (-h)) p,log_neg_above h₁,log_neg_below h₂]
  ring

private lemma edge_split {c : ℂ} (hH : ContinuousOn H (rect a b h))
    (he : ∀ z ∈ rect a b h, z ≠ p → F z = H z + c * (z-p)⁻¹)
    {u v : ℝ} (γ : ℝ → ℂ) (hc : Continuous γ)
    (hγ : ∀ t ∈ [[u,v]], γ t ∈ rect a b h ∧ γ t ≠ p) :
    (∫ t in u..v, F (γ t)) = (∫ t in u..v, H (γ t)) +
      c * ∫ t in u..v, (γ t-p)⁻¹ := by
  have h₁ : IntervalIntegrable (fun t => H (γ t)) volume u v :=
    (hH.comp hc.continuousOn fun t ht => (hγ t ht).1).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t => c * (γ t-p)⁻¹) volume u v :=
    (((hc.sub continuous_const).continuousOn.inv₀
      (fun t ht => sub_ne_zero.mpr (hγ t ht).2)).intervalIntegrable).const_mul _
  calc
    _ = ∫ t in u..v, H (γ t) + c * (γ t-p)⁻¹ :=
      intervalIntegral.integral_congr (fun t ht => he _ (hγ t ht).1 (hγ t ht).2)
    _ = _ := by rw [intervalIntegral.integral_add h₁ h₂]; erw [intervalIntegral.integral_const_mul]; rfl

private lemma loop_split {c : ℂ} (ha : a < p.re) (hb : p.re < b) (hl : -h < p.im)
    (hu : p.im < 0) (hH : ContinuousOn H (rect a b h))
    (he : ∀ z ∈ rect a b h, z ≠ p → F z = H z + c * (z-p)⁻¹) :
    loop F a b h = loop H a b h + c * loop (fun z => (z-p)⁻¹) a b h := by
  have hor (y : ℝ) (hy : y ∈ Icc (-h) 0) (hne : y ≠ p.im) :
      ∀ t ∈ [[a,b]], line t y ∈ rect a b h ∧ line t y ≠ p := by
    rw [uIcc_of_le (ha.trans hb).le]
    intro t ht
    refine ⟨by simp only [rect,Complex.mem_reProdIm,line_re,line_im]; exact ⟨ht,hy⟩,?_⟩
    exact fun he => hne (by rw [← line_im t y,he])
  have ver (x : ℝ) (hx : x ∈ Icc a b) (hne : x ≠ p.re) :
      ∀ t ∈ [[-h,0]], line x t ∈ rect a b h ∧ line x t ≠ p := by
    rw [uIcc_of_le (hl.trans hu).le]
    intro t ht
    refine ⟨by simp only [rect,Complex.mem_reProdIm,line_re,line_im]; exact ⟨hx,ht⟩,?_⟩
    exact fun he => hne (by rw [← line_re x t,he])
  have hab := (ha.trans hb).le
  have hh := (hl.trans hu).le
  have top := edge_split hH he _ (by unfold line; fun_prop)
    (hor 0 ⟨hh,le_rfl⟩ hu.ne')
  have bot := edge_split hH he _ (by unfold line; fun_prop)
    (hor (-h) ⟨le_rfl,hh⟩ hl.ne)
  have left := edge_split hH he _ (by unfold line; fun_prop)
    (ver a ⟨le_rfl,hab⟩ ha.ne)
  have right := edge_split hH he _ (by unfold line; fun_prop)
    (ver b ⟨hab,le_rfl⟩ hb.ne')
  unfold loop up
  rw [top,bot,left,right]
  ring

/-- Rectangular contour formula for a quotient with one simple pole.
The left edge is traversed upward. -/
theorem loop_residue {G : ℂ → ℂ} (ha : a < p.re) (hb : p.re < b)
    (hl : -h < p.im) (hu : p.im < 0)
    (hF : DifferentiableOn ℂ F (rect a b h)) (hG : DifferentiableOn ℂ G (rect a b h))
    (h₀ : G p = 0) (hd : deriv G p ≠ 0) (hn : ∀ z ∈ rect a b h, z ≠ p → G z ≠ 0) :
    loop (fun z => F z / G z) a b h = F p / deriv G p * (-2 * π * I) := by
  have hp : rect a b h ∈ 𝓝 p := by
    exact mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      (show p ∈ Ioo a b ×ℂ Ioo (-h) 0 from ⟨⟨ha,hb⟩,hl,hu⟩))
      (fun _ hx => ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩)
  have h₁ : ∀ z ∈ rect a b h, dslope G p z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z p with rfl|hne
    · rwa [dslope_same]
    rw [dslope_of_ne G hne,slope_def_field,h₀,sub_zero]
    exact div_ne_zero (hn z hz hne) (sub_ne_zero.mpr hne)
  let U := fun z => F z / dslope G p z
  have hU : DifferentiableOn ℂ U (rect a b h) :=
    hF.div ((Complex.differentiableOn_dslope hp).mpr hG) h₁
  have hV := (Complex.differentiableOn_dslope hp).mpr hU
  have he (z : ℂ) (hz : z ∈ rect a b h) (hne : z ≠ p) :
      F z / G z = dslope U p z + (F p / deriv G p) * (z-p)⁻¹ := by
    rw [dslope_of_ne _ hne,slope_def_field]
    unfold U
    rw [dslope_of_ne _ hne,slope_def_field,h₀,sub_zero,dslope_same]
    have hz' := hn z hz hne
    have hzp := sub_ne_zero.mpr hne
    field_simp
    ring
  rw [loop_split ha hb hl hu hV.continuousOn he,loop_inv ha hb hl hu,
    loop_zero (ha.trans hb).le (by linarith) hV,zero_add]

end MMSE.Inverse.Mellin
