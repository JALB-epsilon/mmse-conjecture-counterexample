import UMRect

/-! # Ray integrals and horizontal contour deformation -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {a h c C : ℝ} {F : ℂ → ℂ}

lemma ray_int {f : ℝ → ℂ} (ha : 0 ≤ a) (hc : c < 0) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Ioi a))
    (hb : ∀ x : ℝ, a ≤ x → ‖f x‖ ≤ C * Real.exp (c*x)) :
    IntegrableOn f (Ioi a) ∧ ‖∫ x : ℝ in Ioi a, f x‖ ≤ C / -c := by
  have hi := Integrable.const_mul (integrableOn_exp_mul_Ioi hc a) C
  have hm : ∀ᵐ x : ℝ ∂volume.restrict (Ioi a), ‖f x‖ ≤ C * Real.exp (c*x) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => hb x (le_of_lt hx))
  refine ⟨hi.mono' (hf.aestronglyMeasurable measurableSet_Ioi) hm,
    (norm_integral_le_of_norm_le hi hm).trans ?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi hc,neg_div,← div_neg,mul_div_assoc']
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le ha))) (by linarith)

lemma up_tends_zero (hh : 0 ≤ h) (hc : c < 0)
    (hb : ∀ᶠ x : ℝ in atTop, ∀ t ∈ Icc (-h) 0, ‖F (line x t)‖ ≤ C * Real.exp (c*x)) :
    Tendsto (fun x => up F x h) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => C * Real.exp (c*x) * |0 - -h|) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => Real.exp (c*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
    simpa using (ht.const_mul C).mul_const |0 - -h|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hb] with x hx
  rw [up,norm_mul,Complex.norm_I,one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  rw [uIoc_of_le (neg_nonpos.mpr hh)]
  exact fun t ht => hx t (Ioc_subset_Icc_self ht)

def lowerRay (F : ℂ → ℂ) (a h : ℝ) := ∫ x : ℝ in Ioi a, F (line x (-h))

theorem shift {P : ℂ} (ht : IntegrableOn (fun x : ℝ => F x) (Ioi a))
    (hb : IntegrableOn (fun x : ℝ => F (line x (-h))) (Ioi a))
    (hc : Tendsto (fun b => up F b h) atTop (𝓝 0))
    (hl : ∀ᶠ b : ℝ in atTop, loop F a b h = P) :
    upper F a h = lowerRay F a h + P := by
  have h₁ := (intervalIntegral_tendsto_integral_Ioi a ht tendsto_id).const_add (up F a h)
  have h₂ := ((intervalIntegral_tendsto_integral_Ioi a hb tendsto_id).add hc).add_const P
  rw [add_zero] at h₂
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
  filter_upwards [hl] with b he
  simp only [loop,line_zero] at he
  simp only [id_eq]
  linear_combination he

end MMSE.Inverse.Mellin
