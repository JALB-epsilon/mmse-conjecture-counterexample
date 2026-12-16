import ZPRecurrence

/-! # The constant term detected by a real Gaussian integral -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

variable {s r d e : ℝ} {F : ℂ → ℂ → ℂ} {l : Filter ℝ}

lemma small (hd : 0 < d) : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ d := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hd).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with s hs hs'
  exact ⟨hs,hs'.le⟩

lemma lift_interval (hr : 0 < r) (hr' : r ≤ d) :
    MapsTo (fun t : ℝ => (t:ℂ)) (uIcc (-r) r) (closedBall (0:ℂ) d) := by
  intro t ht
  rw [uIcc_of_le (by linarith : -r ≤ r)] at ht
  exact mem_closedBall_zero_iff.mpr (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans hr')

lemma real_weight (s t : ℝ) :
    gauss s t = (Real.exp (-t^2/(2*s)) : ℂ) := by
  simp [gauss]

lemma integrand_cont (h : ContinuousOn (Function.uncurry F)
    (closedBall (0:ℂ) e ×ˢ closedBall (0:ℂ) d))
    (hr : 0 < r) (hr' : r ≤ d) (hs : 0 < s) (hs' : s ≤ e) :
    ContinuousOn (fun t : ℝ => gauss s t * F s t) (uIcc (-r) r) := by
  apply ((gauss_cont s).comp Complex.continuous_ofReal).continuousOn.mul
  refine h.comp (f := fun t : ℝ => ((s:ℂ),(t:ℂ)))
    (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) ?_
  intro t ht
  exact ⟨mem_closedBall_zero_iff.mpr ((Complex.norm_of_nonneg hs.le).trans_le hs'),
    lift_interval hr hr' ht⟩

/-- A real Gaussian has mass at least proportional to s on the smaller interval. -/
private lemma weight_min (hs : 0 < s) (hs' : s ≤ r) (hs1 : s ≤ 1) :
    s * Real.exp (-1) ≤ ∫ t : ℝ in -r..r, Real.exp (-t^2/(2*s)) * (1/2) := by
  let f := fun t : ℝ => Real.exp (-t^2/(2*s)) * (1/2)
  have h : Continuous f := by unfold f; fun_prop
  calc
    _ = ∫ _ : ℝ in -s..s, Real.exp (-1) * (1/2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ t : ℝ in -s..s, f t := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (h.intervalIntegrable _ _) (fun t ht => ?_)
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
      nlinarith [sq_le_sq' ht.1 ht.2]
    _ ≤ _ := intervalIntegral.integral_mono_interval (neg_le_neg hs') (by linarith) hs'
      (Eventually.of_forall (fun t => by change 0 ≤ f t; unfold f; positivity))
      (h.intervalIntegrable _ _)

private lemma projection_min {f : ℝ → ℂ} {a : ℂ}
    (hf : ContinuousOn (fun t : ℝ => gauss s t * f t) (uIcc (-r) r))
    (hs : 0 < s) (hs' : s ≤ r) (hs1 : s ≤ 1)
    (ha : ∀ t ∈ uIcc (-r) r, 1/2 ≤ (f t / a).re) :
    Real.exp (-1) ≤ (((∫ t : ℝ in -r..r, gauss s t * f t) / (s:ℂ)) / a).re := by
  let g := fun t : ℝ => gauss s t * f t / a
  have hg : ContinuousOn g (uIcc (-r) r) := hf.div_const _
  have hk : ContinuousOn (fun t => Complex.reCLM (g t)) (uIcc (-r) r) :=
    Complex.reCLM.continuous.comp_continuousOn hg
  rw [div_right_comm, Complex.div_ofReal_re, le_div_iff₀ hs, mul_comm]
  erw [← intervalIntegral.integral_div (a := -r) (b := r) (μ := volume) a
      (fun t : ℝ => gauss s t * f t)]
  change _ ≤ Complex.reCLM (∫ t : ℝ in -r..r, g t)
  erw [← Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume))]
  refine (weight_min hs hs' hs1).trans
    (intervalIntegral.integral_mono_on (by linarith)
      ((show Continuous (fun t : ℝ => Real.exp (-t^2/(2*s)) * (1/2)) by fun_prop).intervalIntegrable _ _)
      hk.intervalIntegrable ?_)
  intro t ht
  change _ ≤ (g t).re
  unfold g
  rw [mul_div_assoc, real_weight, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (ha t (by rwa [uIcc_of_le (by linarith : -r ≤ r)]))
    (Real.exp_pos _).le

/-- A flat weighted integral of a jointly continuous germ has zero constant term. -/
lemma flat_zero [l.NeBot] (hl : l ≤ 𝓝[>] 0) (hf : Flat l F) (he : 0 < e) (hd : 0 < d)
    (h : ContinuousOn (Function.uncurry F) (closedBall (0:ℂ) e ×ˢ closedBall (0:ℂ) d)) :
    F 0 0 = 0 := by
  by_contra hn
  let p := fun z : ℂ × ℂ => (F z.1 z.2 / F 0 0).re
  have hp : ContinuousAt p (0,0) :=
    Complex.continuous_re.continuousAt.comp
      ((h.continuousAt (prod_mem_nhds (closedBall_mem_nhds _ he)
        (closedBall_mem_nhds _ hd))).div_const _)
  have h1 : 1/2 < p (0,0) := by simp [p, div_self hn]; norm_num
  have h2 := hp.tendsto.eventually_const_le h1
  obtain ⟨δ,hδ,hbox⟩ := nhds_basis_closedBall.mem_iff.mp h2
  obtain ⟨r,hr,hr'⟩ := (hf.and (small (lt_min hd hδ))).exists
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp ((hr 1).div_const (F 0 0))
  simp only [Function.comp_def, zero_div, Complex.zero_re, pow_one] at hlim
  apply (Real.exp_pos (-1)).not_ge
  refine ge_of_tendsto hlim ?_
  filter_upwards [((small (lt_min (lt_min he hr'.1) one_pos)).filter_mono hl)] with s hs
  obtain ⟨hs,hse,hsr,hs1⟩ := show 0 < s ∧ s ≤ e ∧ s ≤ r ∧ s ≤ 1 from
    ⟨hs.1, (le_min_iff.mp (le_min_iff.mp hs.2).1).1, (le_min_iff.mp (le_min_iff.mp hs.2).1).2,
      (le_min_iff.mp hs.2).2⟩
  obtain ⟨hrd,hrδ⟩ := le_min_iff.mp hr'.2
  apply projection_min (f := fun t : ℝ => F s t) (integrand_cont h hr'.1 hrd hs hse)
    hs hsr hs1
  intro t ht
  have hst : ((s:ℂ),(t:ℂ)) ∈ closedBall ((0,0) : ℂ × ℂ) δ := by
    rw [mem_closedBall, Prod.dist_eq]
    apply max_le _ (mem_closedBall.mp (lift_interval hr'.1 hrδ ht))
    simpa only [dist_zero_right, Complex.norm_of_nonneg hs.le] using hsr.trans hrδ
  exact hbox hst

lemma boundary (hr : r ≠ 0) (n : ℕ) (z : ℂ) :
    Tendsto (fun s : ℝ => gauss s r * z / (s:ℂ)^n) (𝓝[>] 0) (𝓝 0) := by
  let b : ℝ := r^2 / 2
  have hb : 0 < b := by unfold b; positivity
  have htop := tendsto_inv_nhdsGT_zero.const_mul_atTop hb
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp htop).div_const (b^n)
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).mul_const z
  simp only [Function.comp_def, zero_div, Complex.ofReal_zero, zero_mul] at h
  refine h.congr' (Eventually.of_forall (fun s => ?_))
  dsimp only
  rw [real_weight, show -(r^2) / (2 * s) = -(b * s⁻¹) by unfold b; ring]
  rw [mul_pow, inv_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hb.ne')]
  push_cast
  ring

end Primitive

end Low

end MMSE
