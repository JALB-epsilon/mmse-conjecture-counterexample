import HXWave

/-! # Analytic cosine transforms on a half-line

Exponential decay controls the complex Fourier integral and its first derivative
on the half-plane with imaginary part greater than `-b/2`. The real part on the real
axis gives a bounded, even, real analytic cosine transform.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Horizon

namespace Kernel

variable {R : ℝ → ℝ} {b C v : ℝ} {z : ℂ}

def cosine (R : ℝ → ℝ) (t : ℝ) := ∫ v in Ioi (0:ℝ), R v * Real.cos (v*t)

lemma integrable (hb : 0 < b) (hR : ContinuousOn R (Ici 0))
    (hC : ∀ v ≥ 0, |R v| ≤ C * Real.exp (-b*v)) : IntegrableOn R (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul C).mono'
    ((hR.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  rw [Real.norm_eq_abs]
  exact hC v (mem_Ioi.mp hv).le

private def integrand (R : ℝ → ℝ) (z : ℂ) (v : ℝ) :=
  (R v : ℂ) * Complex.exp ((v:ℂ)*z*Complex.I)

private def derivand (R : ℝ → ℝ) (z : ℂ) (v : ℝ) :=
  integrand R z v * ((v:ℂ)*Complex.I)

private lemma deriv_integrand (R : ℝ → ℝ) (v : ℝ) (z : ℂ) :
    HasDerivAt (fun u => integrand R u v) (derivand R z v) z := by
  have h := ((((hasDerivAt_id' z).const_mul (v:ℂ)).mul_const Complex.I).cexp).const_mul (R v:ℂ)
  simpa only [integrand,derivand,mul_one,mul_assoc] using h

private lemma integrand_cont (hR : ContinuousOn R (Ici 0)) (z : ℂ) :
    ContinuousOn (integrand R z) (Ioi 0) := by
  have hc := hR.mono Ioi_subset_Ici_self
  unfold integrand
  fun_prop

private lemma integrand_bound (hC : ∀ v ≥ 0, |R v| ≤ C * Real.exp (-b*v))
    (hz : -(b/2) < z.im) (hv : 0 ≤ v) :
    ‖integrand R z v‖ ≤ C * Real.exp (-(b/2)*v) := by
  have hpos : 0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0 le_rfl)
  rw [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    Complex.mul_I_re,Complex.im_ofReal_mul]
  refine (mul_le_mul_of_nonneg_right (hC v hv) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hpos
  rw [Real.exp_le_exp]
  nlinarith

private lemma integrand_int (hb : 0 < b) (hR : ContinuousOn R (Ici 0))
    (hC : ∀ v ≥ 0, |R v| ≤ C * Real.exp (-b*v)) (hz : -(b/2) < z.im) :
    IntegrableOn (integrand R z) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hb)) 0).const_mul C).mono'
    ((integrand_cont hR z).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact integrand_bound hC hz (mem_Ioi.mp hv).le

private lemma differentiable_integral (hb : 0 < b) (hR : ContinuousOn R (Ici 0))
    (hC : ∀ v ≥ 0, |R v| ≤ C * Real.exp (-b*v)) (hz : -(b/2) < z.im) :
    DifferentiableAt ℂ (fun u => ∫ v in Ioi (0:ℝ), integrand R u v) z := by
  have hmem : {u : ℂ | -(b/2) < u.im} ∈ 𝓝 z :=
    Complex.continuous_im.continuousAt (Ioi_mem_nhds hz)
  have hd : ContinuousOn (derivand R z) (Ioi 0) :=
    (integrand_cont hR z).mul (by fun_prop)
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 1)
    (le_refl (1:ℝ)) (half_pos hb)
  simp only [Real.rpow_one] at hi
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := integrand R)
    (F' := derivand R) hmem ?_ (integrand_int hb hR hC hz)
    (hd.aestronglyMeasurable measurableSet_Ioi) ?_ (hi.const_mul C) ?_).2.differentiableAt
  · exact Eventually.of_forall (fun u =>
      (integrand_cont hR u).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    intro u hu
    have hp := (mem_Ioi.mp hv).le
    rw [derivand,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg hp,
      mul_comm v,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (integrand_bound hC hu hp) hp
  · exact ae_of_all _ (fun v u _ => deriv_integrand R v u)

private lemma cosine_analytic (hb : 0 < b) (hR : ContinuousOn R (Ici 0))
    (hC : ∀ v ≥ 0, |R v| ≤ C * Real.exp (-b*v)) (x : ℝ) :
    AnalyticAt ℝ (cosine R) x := by
  let G := fun z : ℂ => ∫ v in Ioi (0:ℝ), integrand R z v
  have h₀ (t : ℝ) : -(b/2) < (t:ℂ).im := by rw [Complex.ofReal_im]; linarith
  have h : AnalyticAt ℂ G (x:ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Complex.continuous_im.continuousAt (Ioi_mem_nhds (h₀ x))] with z hz
    exact differentiable_integral hb hR hC hz
  refine h.re_ofReal.congr (Eventually.of_forall (fun t => ?_))
  change Complex.reCLM (∫ v in Ioi (0:ℝ), integrand R t v) = cosine R t
  erw [← Complex.reCLM.integral_comp_comm (integrand_int hb hR hC (h₀ t))]
  apply integral_congr_ae
  filter_upwards with v
  change (integrand R t v).re = R v * Real.cos (v*t)
  rw [integrand,Complex.re_ofReal_mul,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem cosine_mode (hb : 0 < b) (hR : ContinuousOn R (Ici 0))
    (hC : ∀ v ≥ 0, |R v| ≤ C * Real.exp (-b*v)) : Mode (cosine R) := by
  refine ⟨fun t _ => cosine_analytic hb hR hC t,fun t => by simp [cosine,mul_neg],
    ∫ v in Ioi (0:ℝ), |R v|,fun t => ?_⟩
  rw [cosine,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable hb hR hC).abs
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

end Kernel

end Horizon

end MMSE
