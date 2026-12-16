import ACCost

/-! # From a local Gaussian integral to the first differing coefficient -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Spectrum

variable {p q : Triple ℝ} (A : Spectrum p) (B : Spectrum q)


open Low Low.Primitive Metric

variable {r s : ℝ} {n : ℕ}

lemma local_integral (hs : 0 < s) (hr : 0 < r) :
    (∫ t : ℝ in -r..r, gauss s t * A.diff B s t) =
      ↑(√s * (√(2*π) * (insideMM A.S p.w r s - insideMM B.S q.w r s))) := by
  let F := (Icc (-r) r).indicator (fun t : ℝ => gauss s t * A.diff B s t)
  have hscale : (∫ t : ℝ in -r..r, gauss s t * A.diff B s t) =
      ↑(√s) * ∫ y : ℝ, F (√s*y) := by
    have hp := Real.sqrt_pos.mpr hs
    rw [intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc,Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hp)]
    erw [Complex.real_smul,Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have hf (y : ℝ) :
      F (√s*y) = ↑(√(2*π)*(insideRisk A.S p.w r s y - insideRisk B.S q.w r s y)) := by
    dsimp only [F,insideRisk]
    by_cases hy : y ∈ Low.band r s
    · have he : √s*y ∈ Icc (-r) r := hy
      simp only [indicator_of_mem he,indicator_of_mem hy,diff,mul_sub,A.cost_scaled hs,
        B.cost_scaled hs,Complex.ofReal_sub]
    have he : √s*y ∉ Icc (-r) r := hy
    simp [indicator_of_notMem he,indicator_of_notMem hy]
  rw [hscale]
  simp only [hf]
  erw [integral_complex_ofReal,integral_const_mul,integral_sub (inside_int A.pos r s)
    (inside_int B.pos r s),← Complex.ofReal_mul]
  rfl

def coefficient (n : ℕ) := layer (A.diff B) n 0 - deriv (prim (A.diff B) n) 0

lemma regular (n : ℕ) : A.coefficient B n = 0 ↔ Low.Primitive.Regular (A.diff B) n := by
  rw [coefficient,sub_eq_zero,Low.Primitive.Regular,eq_comm]

private lemma local_order (hr : ∀ i < n, A.coefficient B i = 0) :
    ∃ d > 0, Tendsto (fun s : ℝ =>
      (↑((insideMM A.S p.w d s - insideMM B.S q.w d s)/s^n):ℂ))
      (𝓝[>] 0) (𝓝 (A.coefficient B n)) := by
  obtain ⟨U,H⟩ := A.region B
  obtain ⟨d,hd,_,hU,C,hC,h⟩ := H.disk H.zero
  have hc : (√(2*π):ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(2*π) ≠ 0)
  have ht := (h.order_limit hd hC H hU (n:=n)
    (fun i hi => (A.regular B i).mp (hr i hi))).div_const (√(2*π):ℂ)
  rw [mul_div_cancel_left₀ _ hc] at ht
  refine ⟨d,hd,ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (√s:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (show 0 < s from hs)).ne'
  rw [localIntegral,A.local_integral B hs hd]
  push_cast
  field_simp

lemma limit (hr : ∀ i < n, A.coefficient B i = 0) {c : ℝ} (hc : A.coefficient B n = c) :
    Tendsto (fun s : ℝ => (mmse A.law s - mmse B.law s)/s^n)
      (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨d,hd,hlim⟩ := A.local_order B hr
  rw [hc] at hlim
  have he := (negligible_complement A.pos hd n).sub (negligible_complement B.pos hd n)
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp hlim).add he
  simp only [Function.comp_def,Complex.ofReal_re,sub_zero,add_zero] at ht
  refine ht.congr (fun s => ?_)
  rw [A.mmse_eq,B.mmse_eq]
  ring


end Spectrum

end Three

end MMSE
