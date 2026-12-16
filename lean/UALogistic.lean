import UAModel

/-! # Analytic continuation of the central three-site model -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Mellin

lemma logistic_den_lower (hN : Real.exp (-N/8) ≤ 1/2)
    (ht : s.re ≤ 7*N/4) (z : ℝ) : 1/2 ≤ ‖den (level N z) s‖ := by
  have he : ‖Complex.exp (s/2 - level N z)‖ ≤ 1/2 := by
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]
    exact (Real.exp_le_exp.mpr (by linarith [level_ge N z])).trans hN
  have h := norm_sub_norm_le (1 : ℂ) (-Complex.exp (s/2 - level N z))
  rw [sub_neg_eq_add, norm_neg, norm_one] at h
  unfold den
  linarith

lemma tanh_abs_le (z : ℝ) : |Real.tanh z| ≤ 1 :=
  abs_le.mpr ⟨(Real.neg_one_lt_tanh z).le, (Real.tanh_lt_one z).le⟩

lemma logistic_bound (hN : Real.exp (-N/8) ≤ 1/2) (ht : s.re ≤ 7*N/4)
    {a : ℝ} (ha : 2*a ≤ s⁻¹.re) (z : ℝ) :
    ‖logisticInside N s z‖ ≤ 2 * Real.exp (-a*z^2) := by
  have he : ‖Complex.exp (-(z : ℂ)^2/(2*s))‖ ≤ Real.exp (-a*z^2) := by
    have hh : -(z : ℂ)^2/(2*s) = ((-(z^2/2) : ℝ) : ℂ) * s⁻¹ := by
      push_cast
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hh, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg z)]
  have hd := logistic_den_lower hN ht z
  rw [logisticInside, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (by linarith : 0 < ‖den (level N z) s‖)]
  calc
    _ ≤ Real.exp (-a*z^2) * 1^2 :=
      mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) (tanh_abs_le z) 2)
        (sq_nonneg _) (Real.exp_pos _).le
    _ = 2 * Real.exp (-a*z^2) * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

lemma logistic_analytic (hN : Real.exp (-N/8) ≤ 1/2) (hp : 0 < s.re)
    (ht : s.re < 7*N/4) : AnalyticAt ℂ (logistic N) s := by
  have hs : s ≠ 0 := by rintro rfl; simp at hp
  have hi : 0 < s⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hp (Complex.normSq_pos.mpr hs)
  let a := s⁻¹.re/4
  have ha : 0 < a := by unfold a; positivity
  have hm : ∀ z, AEStronglyMeasurable (logisticInside N z) volume := by
    intro z
    apply Measurable.aestronglyMeasurable
    unfold logisticInside den level
    simp_rw [Real.tanh_eq]
    fun_prop
  refine (cpow_analytic hp (1/2)).mul (holomorphic_integral (F := logisticInside N)
    ((integrable_exp_neg_mul_sq ha).const_mul 2) hm ?_)
  have hci : ContinuousAt (fun z : ℂ => z⁻¹.re) s :=
    Complex.continuous_re.continuousAt.comp (continuousAt_id.inv₀ hs)
  have hlow : 2*a < s⁻¹.re := by unfold a; linarith
  filter_upwards [hci.eventually (lt_mem_nhds hlow),
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds ht),
    eventually_ne_nhds hs] with z hzi hzt hz
  intro x
  have hd : den (level N x) z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (logistic_den_lower hN hzt.le x))
  refine ⟨?_, logistic_bound hN hzt.le hzi.le x⟩
  unfold logisticInside
  refine DifferentiableAt.div ?_ ?_ hd
  · fun_prop (disch := simp [hz])
  · unfold den
    fun_prop

end Mellin

lemma Sector.convex (A : ℝ) : Convex ℝ {s : ℂ | Sector A s} := by
  intro z hz w hw a b ha hb hab
  change Sector A z at hz
  change Sector A w at hw
  constructor
  · exact hz.large
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    rcases ha.eq_or_lt with h|h
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hz.pos.le) (mul_pos hb' hw.pos)
    · exact add_pos_of_pos_of_nonneg (mul_pos h hz.pos) (mul_nonneg hb hw.pos.le)
  · simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hz.angle ha)
      (mul_le_mul_of_nonneg_left hw.angle hb)).trans_eq (by ring)

namespace Pattern
variable (p : Pattern k d)

private lemma midGain_frequently (N : ℝ) (ht : 0 < t) :
    ∃ᶠ z in 𝓝[≠] (t : ℂ), p.midGain N z =
      (tiny p.base N : ℂ) / (√(2*π) : ℝ) * Mellin.logistic N z := by
  have htend : Tendsto Complex.ofReal (𝓝[>] t) (𝓝[≠] (t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun h => (show t < u from hu).ne' (Complex.ofReal_injective h)
  apply htend.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact p.midGain_real N (ht.trans hu)

theorem midGain_truncated (hP : p.base.Controlled C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : Sector C s) (ht : s.re < 7*N/4) :
    p.midGain N s = (tiny p.base N : ℂ) / (√(2*π) : ℝ) * Mellin.logistic N s := by
  let V := {z : ℂ | Sector C z} ∩ {z | z.re < 7*N/4}
  have hc : Convex ℝ V := (Sector.convex C).inter (convex_halfSpace_re_lt (7*N/4))
  have hn : Real.exp (-N/8) ≤ 1/2 := by
    nlinarith [hs.large, Real.exp_pos (-N/8)]
  have h₁ : AnalyticOnNhd ℂ (p.midGain N) V := fun _ hz =>
    p.midGain_analytic hP hN hz.1 hz.2
  have h₂ : AnalyticOnNhd ℂ (fun z => (tiny p.base N : ℂ) / (√(2*π) : ℝ) *
      Mellin.logistic N z) V := fun _ hz =>
    analyticAt_const.mul (Mellin.logistic_analytic hn (show Sector C _ from hz.1).pos hz.2)
  have hm : (s.re : ℂ) ∈ V := ⟨Sector.ofReal hs.large hs.pos, ht⟩
  exact h₁.eqOn_of_preconnected_of_frequently_eq h₂ hc.isPreconnected hm
    (p.midGain_frequently N hs.pos) ⟨hs, ht⟩


def modelGain (N : ℝ) (s : ℂ) : ℂ :=
  (tiny p.base N : ℂ) / (√(2*π) : ℝ) * Mellin.logistic N s

/-- The three-site model approximates the inserted-atom response on the
truncated angular sector. -/
theorem model_error (hP : p.base.Controlled C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : Sector C s) (ht : s.re < 7*N/4) :
    ‖p.insertGain N s - p.modelGain N s‖ ≤
      p.gainCost (4*C+1) * tiny p.base N * ‖s‖ * Real.exp (-s.re) := by
  rw [modelGain, ← p.midGain_truncated hP hN hs ht]
  exact p.insert_mid_error (p.block_eventually hP hN hs ht).self_of_nhds
    (by linarith [hs.large]) hs.pos hs.norm_le

/-- On the positive real axis the same estimate holds without a truncation. -/
theorem model_error_real (N : ℝ) (ht : 0 < t) :
    ‖p.insertGain N t - p.modelGain N t‖ ≤
      p.gainCost 1 * tiny p.base N * t * Real.exp (-t) := by
  rw [modelGain, ← p.midGain_real N ht]
  have he : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  simpa only [he, Complex.ofReal_re] using p.insert_mid_error (p.block_real N t)
    zero_le_one ht (by rw [he, Complex.ofReal_re]; linarith)

end Pattern
end Inverse

end MMSE
