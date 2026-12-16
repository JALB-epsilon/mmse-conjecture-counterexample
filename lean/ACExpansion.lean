import ACDensity

/-! # Asymptotic expansion of one three-site law through eighth order -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Spectrum

variable {p q : Triple ℝ} (A : Spectrum p) (B : Spectrum q)


open Low Low.Primitive

variable {r s : ℝ}

private lemma gaussian_density (hs : 0 < s) (y : ℝ) :
    gauss s ↑(√s*y) = ↑(√(2*π)*density y) := by
  have h : -((√s*y)^2)/(2*s) = -y^2/2 := by
    rw [mul_pow,Real.sq_sqrt hs.le]
    field_simp
  rw [density,mul_inv_cancel_left₀ (by positivity),←h,gauss,Complex.ofReal_exp]
  push_cast
  rfl

private lemma local_remainder (hs : 0 < s) (hr : 0 < r) :
    localIntegral A.remainder r s =
      ↑(√s * (√(2*π) * (insideMM A.S p.w r s - p.poly s * (∫ y, insideDensity r s y)))) := by
  let F := (Icc (-r) r).indicator (fun t : ℝ => gauss s t * A.remainder s t)
  have hscale : localIntegral A.remainder r s = ↑(√s) * ∫ y : ℝ, F (√s*y) := by
    have hp := Real.sqrt_pos.mpr hs
    rw [localIntegral,intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc,Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hp)]
    erw [Complex.real_smul,Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have hf (y : ℝ) :
      F (√s*y) = ↑(√(2*π)*(insideRisk A.S p.w r s y - p.poly s * insideDensity r s y)) := by
    dsimp only [F,insideRisk,insideDensity]
    by_cases hy : y ∈ Low.band r s
    · have he : √s*y ∈ Icc (-r) r := hy
      rw [indicator_of_mem he,indicator_of_mem hy,indicator_of_mem hy,remainder,mul_sub,
        A.cost_scaled hs,gaussian_density hs,p.poly_real]
      push_cast
      ring
    have he : √s*y ∉ Icc (-r) r := hy
    simp [indicator_of_notMem he,indicator_of_notMem hy]
  rw [hscale]
  simp only [hf]
  erw [integral_complex_ofReal,integral_const_mul,integral_sub (inside_int A.pos r s)
    ((inside_density_integrable r s).const_mul (p.poly s)),integral_const_mul,← Complex.ofReal_mul]
  rfl

lemma expansion :
    Tendsto (fun s : ℝ => (mmse A.law s - p.poly s)/s^8) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := A.integrated_remainder
  have hc : (√(2*π):ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(2*π) ≠ 0)
  have h : Tendsto (fun s : ℝ => (↑((insideMM A.S p.w r s -
      p.poly s * (∫ y, insideDensity r s y))/s^8):ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := ht.div_const (√(2*π):ℂ)
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (√s:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (show 0 < s from hs)).ne'
    rw [A.local_remainder hs hr]
    push_cast
    field_simp
  have hh := Complex.continuous_re.continuousAt.tendsto.comp h
  simp only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] at hh
  have hp := (p.poly_continuous.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have hv := (hh.add (negligible_complement A.pos hr 8)).sub (hp.mul (density_tail hr))
  rw [add_zero,mul_zero,sub_self] at hv
  refine hv.congr (fun s => ?_)
  rw [A.mmse_eq]
  ring


end Spectrum

end Three

end MMSE
