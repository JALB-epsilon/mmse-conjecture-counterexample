import NCFunctional

/-! # A complex neighborhood independent of the observed input -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace CompactLaw

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a R B x z : ℝ} {s : ℂ}

private def weight (μ : Measure ℝ) (s z : ℂ) := ∫ x : ℝ, ‖tilt s z x‖ ∂μ

private lemma cont_tilt (s z : ℂ) : Continuous (tilt s z) := by
  unfold tilt
  fun_prop

private lemma weight_pos (hμ : IsCompact μ.support) (s z : ℂ) :
    0 < weight μ s z := by
  refine (integral_pos_iff_support_of_nonneg (fun x => norm_nonneg _)
    (compact_int hμ (cont_tilt s z).norm)).mpr ?_
  rw [show Function.support (fun x => ‖tilt s z x‖) = univ from
    eq_univ_of_forall fun x => norm_ne_zero_iff.mpr (Complex.exp_ne_zero _), measure_univ]
  exact zero_lt_one

private lemma moment_bound (hμ : IsCompact μ.support) (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R)
    (s z : ℂ) (k : ℕ) : ‖moment μ k s z‖ ≤ weight μ s z * R^k := by
  rw [moment, weight, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (compact_int hμ ?_) (compact_int hμ ?_) ?_)
  · unfold tilt
    fun_prop
  · unfold tilt
    fun_prop
  filter_upwards [hR] with x hx
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (norm_nonneg _)

private lemma phase_bound (h : 0 < R) (hs : ‖s-a‖ ≤ 1 / R^2) (hx : |x| ≤ R) (z : ℝ) :
    ‖tilt s z x‖ ≤ 2 * (tilt s z x).re := by
  let u := (x:ℂ)*z - s*(x:ℂ)^2/2
  have him : |s.im| ≤ 1 / R^2 := by
    simpa using (Complex.abs_im_le_norm (s-a)).trans hs
  have hx₂ : x^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hu : u.im = -(s.im*x^2/2) := by
    simp [u, pow_two]
  have hphase : |u.im| ≤ 1/2 := by
    rw [hu, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul,
      abs_of_nonneg (sq_nonneg x)]
    gcongr
    have ht := mul_le_mul him hx₂ (sq_nonneg _) (by positivity)
    exact ht.trans_eq (div_mul_cancel₀ _ (by positivity))
  have hcos : 1/2 ≤ Real.cos u.im := by
    have ht := Real.abs_cos_sub_cos_le u.im 0
    rw [Real.cos_zero, sub_zero] at ht
    linarith [(abs_le.mp (ht.trans hphase)).1]
  change ‖Complex.exp u‖ ≤ 2 * (Complex.exp u).re
  rw [Complex.norm_exp, Complex.exp_re]
  nlinarith [mul_le_mul_of_nonneg_left hcos (Real.exp_pos u.re).le]

private lemma denominator (hμ : IsCompact μ.support) (h : 0 < R)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (hs : ‖s-a‖ ≤ 1 / R^2) (z : ℝ) :
    weight μ s z ≤ 2 * ‖moment μ 0 s z‖ := by
  have ht := compact_int hμ (cont_tilt s z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num : (0:ℝ) ≤ 2))
  simp only [moment, pow_zero, mul_one]
  change _ ≤ 2 * RCLike.re (∫ x, tilt s z x ∂μ)
  erw [← integral_re ht, ← integral_const_mul]
  refine integral_mono_ae ht.norm (ht.re.const_mul 2) ?_
  exact hR.mono fun x hx => phase_bound h hs hx z

private lemma quotient (hμ : IsCompact μ.support) (h : 0 < R)
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (hs : ‖s-a‖ ≤ 1 / R^2) (z : ℝ) :
    AnalyticAt ℂ (Function.uncurry (Q μ)) (s,z) ∧
      ‖Q μ s z‖ ≤ 3 * R^2 * weight μ s z := by
  have hw := weight_pos hμ s z
  have hd := denominator hμ h hR hs z
  have hp : 0 < ‖moment μ 0 s z‖ := by linarith
  have h₁ := moment_bound hμ hR s z 1
  rw [pow_one] at h₁
  refine ⟨(analytic_moment hμ 2 _).sub
    (((analytic_moment hμ 1 _).pow 2).div (analytic_moment hμ 0 _) (norm_pos_iff.mp hp)), ?_⟩
  rw [Q]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_pow]
  have ht : ‖moment μ 1 s z‖^2 / ‖moment μ 0 s z‖ ≤ 2 * R^2 * weight μ s z := by
    rw [div_le_iff₀ hp]
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
    convert mul_le_mul_of_nonneg_left hd (show 0 ≤ R^2 * weight μ s z by positivity)
      using 1 <;> ring
  linarith [moment_bound hμ hR s z 2]

private lemma tilt_bound (ha : 0 ≤ a) (h : 0 < R) (hB : 0 < B)
    (hs : ‖s-a‖ ≤ 1 / R^2) (hx : |x| ≤ R) (z : ℝ) :
    ‖tilt s z x‖ ≤ Real.exp (R^2/(4*B) + 1/2) * Real.exp (B*z^2) := by
  have hre : |s.re-a| ≤ 1 / R^2 := by
    simpa using (Complex.abs_re_le_norm (s-a)).trans hs
  have hx₂ : x^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hneg : -s.re*x^2 ≤ 1 := by
    calc
      _ ≤ (1/R^2)*R^2 := mul_le_mul (by linarith [(abs_le.mp hre).1])
        hx₂ (sq_nonneg _) (by positivity)
      _ = 1 := div_mul_cancel₀ _ (by positivity)
  have hz : x*z - B*z^2 ≤ R^2/(4*B) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x-2*B*z)]
  rw [tilt, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have he : ((x:ℂ)*z - s*(x:ℂ)^2/2).re = x*z - s.re*x^2/2 := by
    simp [pow_two]
  rw [he]
  linarith

lemma control (hμ : IsCompact μ.support) (a : ℝ) (ha : 0 ≤ a) :
    ∃ d C B : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ B ∧ 2*a*B < 1 ∧
      ∀ s : ℂ, ‖s-a‖ ≤ d → ∀ z : ℝ, AnalyticAt ℂ (Function.uncurry (Q μ)) (s,z) ∧
        ‖Q μ s z‖ ≤ C * Real.exp (B*z^2) := by
  obtain ⟨R,hR,hx⟩ := radius hμ
  have h : 0 < R := by linarith
  let B := 1 / (2*a+1)
  have hB : 0 < B := by unfold B; positivity
  let M := Real.exp (R^2/(4*B) + 1/2)
  have hm : 0 < M := Real.exp_pos _
  refine ⟨1/R^2, 3*R^2*M, B, by positivity, by positivity, hB.le, ?_, ?_⟩
  · rw [show B = 1 / (2*a+1) from rfl, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  intro s hs z
  obtain ⟨han,hq⟩ := quotient hμ h hx hs z
  refine ⟨han,hq.trans ?_⟩
  rw [mul_assoc (3*R^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := (compact_int hμ (cont_tilt s z)).norm
  simpa [weight] using integral_mono_ae ht (integrable_const (M * Real.exp (B*z^2)))
    (hx.mono fun x hx => tilt_bound ha h hB hs hx z)

end CompactLaw

end SamplingLaw

end MMSE
