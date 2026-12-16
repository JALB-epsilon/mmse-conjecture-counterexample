import UJNormal

/-! # Parabolic scaling of the finite segment -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N δ t r : ℝ} {ζ : ℂ}

def scaled (N : ℝ) (ζ : ℂ) :=
  (Ioc 0 (span * √N)).indicator (fun t => (N:ℂ)/lead N ζ * res N ζ (diag (t/√N)))

lemma scaled_mem (hN : 0 < N) (ht : t ∈ Ioc 0 (span * √N)) :
    t / √N ∈ Icc 0 span :=
  ⟨div_nonneg ht.1.le (Real.sqrt_nonneg _),(div_le_iff₀ (by positivity)).mpr ht.2⟩

lemma OnDisk.scaled_meas (hd : OnDisk N) (hN : 0 < N) (ζ : ℂ) :
    AEStronglyMeasurable (scaled N ζ) volume := by
  apply (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
  have hc := (hd.diff ζ).continuousOn
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
  exact continuousOn_const.mul (hc.comp (diag_cont.comp
    (continuous_id'.div_const √N)).continuousOn (fun _ ht => dia_mem (scaled_mem hN ht)))

lemma scaled_integral (hN : 0 < N) (ζ : ℂ) :
    normal N ζ * segment N ζ = direction * ∫ t in Ioi (0:ℝ), scaled N ζ t := by
  have hs := Real.sqrt_pos_of_pos hN
  have hm := mul_pos span_pos hs
  rw [scaled,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hm.le]
  erw [intervalIntegral.integral_const_mul]
  have he := intervalIntegral.integral_comp_div (a:=(0:ℝ)) (b:=span*√N)
    (fun r : ℝ => res N ζ (diag r)) hs.ne'
  rw [zero_div,mul_div_cancel_right₀ _ hs.ne'] at he
  erw [Complex.real_smul] at he
  erw [he,normal,segment]
  ring

lemma scaled_sq (hN : 0 < N) (t : ℝ) : (N:ℂ) * ((t/√N:ℝ):ℂ)^2 = (t:ℂ)^2 := by
  have he : N * (t/√N)^2 = t^2 := by rw [div_pow,Real.sq_sqrt hN.le,mul_div_cancel₀ _ hN.ne']
  exact_mod_cast he

def shape (t : ℝ) (w : Pair) (r : ℝ) :=
  (t:ℂ)^2 * Complex.exp ((t:ℂ)^2 * phase w r) * W r ^ 2 * damp w r

lemma scaled_eq (hN : 0 < N) (h : Steep δ (args N ζ)) (ht : t ∈ Ioc 0 (span*√N)) :
    scaled N ζ t = shape t (args N ζ) (t/√N) := by
  rw [scaled,indicator_of_mem ht,res,power_mul hN h (scaled_mem hN ht),
    scaled_sq hN t,damp_eq N ζ,← W_mul,shape]
  have hl := lead_ne N ζ
  have hs := scaled_sq hN t
  rw [mul_pow]
  calc
    _ = ((N:ℂ) * ((t/√N:ℝ):ℂ)^2) *
        Complex.exp ((t:ℂ)^2 * phase (args N ζ) (t/√N)) * W (t/√N)^2 *
        damp (args N ζ) (t/√N) := by field_simp
    _ = _ := by rw [hs]

end MMSE.Inverse.Mellin
