import UJScale

/-! # Gaussian majorant and limiting integral -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N δ t C : ℝ} {ζ : ℂ}

def quad (b t : ℝ) := t^2 * Real.exp (-b*t^2)

lemma quad_int (hb : 0 < δ) : IntegrableOn (quad δ) (Ioi 0) := by
  simpa only [quad,Real.rpow_two] using integrableOn_rpow_mul_exp_neg_mul_sq hb
    (by norm_num : (-1:ℝ) < 2)

lemma quad_pos (hb : 0 < δ) : 0 < ∫ t in Ioi (0:ℝ), quad δ t := by
  have h₁ : 0 ≤ᶠ[ae (volume.restrict (Ioi (0:ℝ)))] quad δ :=
    ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae h₁ (quad_int hb)).mpr
  refine (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a:=(0:ℝ)))).trans_le (measure_mono ?_)
  intro t ht
  have hp : 0 < t := ht
  exact ⟨show quad δ t ≠ 0 by unfold quad; positivity,ht⟩

lemma W_bound : ∃ C, ∀ r ∈ Icc 0 span, ‖W r‖ ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn
    (fun _ hr => (W_cont hr.1).continuousWithinAt)

lemma scaled_bound (hN : 0 < N) (h : Steep δ (args N ζ))
    (hC : ∀ r ∈ Icc 0 span, ‖W r‖ ≤ C) (t : ℝ) :
    ‖scaled N ζ t‖ ≤ (C^2*2) * quad δ t := by
  by_cases ht : t ∈ Ioc 0 (span*√N)
  · have hr := scaled_mem hN ht
    have hh := h _ hr
    rw [scaled_eq hN h ht,shape,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Complex.norm_exp,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_pow]
    have he : Real.exp (t^2 * (phase (args N ζ) (t/√N)).re) ≤ Real.exp (-δ*t^2) := by
      rw [Real.exp_le_exp,mul_comm (-δ)]
      exact mul_le_mul_of_nonneg_left hh.1.le (sq_nonneg t)
    have hw : ‖W (t/√N)‖^2 ≤ C^2 := by gcongr; exact hC _ hr
    calc
      _ ≤ t^2 * Real.exp (-δ*t^2) * C^2 * 2 := by gcongr; exact hh.2.2.le
      _ = _ := by rw [quad]; ring
  · rw [scaled,indicator_of_notMem ht,norm_zero,quad]
    positivity

lemma shape_cont (t : ℝ) : ContinuousAt (fun p : Pair × ℝ => shape t p.1 p.2) (origin,0) := by
  have hw : ContinuousAt (fun p : Pair × ℝ => W p.2) (origin,0) :=
    (W_cont le_rfl).comp (x:=(origin,0)) (f:=Prod.snd) continuous_snd.continuousAt
  have he := (continuousAt_const (y:=(t:ℂ)^2)).mul (phase_cont (le_refl 0))
  exact ((continuousAt_const.mul he.cexp).mul (hw.pow 2)).mul (damp_cont le_rfl)

lemma shape_zero (t : ℝ) : shape t origin 0 = direction^2 * (quad (1/π) t : ℂ) := by
  rw [shape,phase_zero,W_zero,damp_origin,quad,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_one,show (t:ℂ)^2 * (-1/π) = -(1/π:(ℂ)) * t^2 by ring]
  ring

def amplitude := direction * ∫ t in Ioi (0:ℝ), shape t origin 0

lemma amplitude_ne : amplitude ≠ 0 := by
  unfold amplitude
  simp_rw [shape_zero]
  erw [integral_const_mul,integral_ofReal (𝕜:=ℂ)]
  exact mul_ne_zero direction_ne (mul_ne_zero (pow_ne_zero _ direction_ne)
    (Complex.ofReal_ne_zero.mpr (quad_pos (by positivity)).ne'))

end MMSE.Inverse.Mellin
