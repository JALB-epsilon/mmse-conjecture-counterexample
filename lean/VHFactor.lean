import VABase

/-! # Gaussian factorization for an input perturbed by independent noise -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Heat

namespace Conditioning

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s x y v z : ℝ} {t : ℝ≥0}

def stretch (s : ℝ) (t : ℝ≥0) := 1 + s*t

def reduced (s : ℝ) (t : ℝ≥0) := s / stretch s t

def offset (s : ℝ) (t : ℝ≥0) (y v : ℝ) := stretch s t * v - √s*t*y

def drift (s : ℝ) (t : ℝ≥0) (x y : ℝ) := √s*t*(y - √s*x) / stretch s t

def residualVar (s : ℝ) (t : ℝ≥0) : ℝ≥0 := t / (1+s.toNNReal*t)

lemma stretch_pos (hs : 0 ≤ s) (t : ℝ≥0) : 0 < stretch s t := by
  unfold stretch
  positivity

lemma residualVar_coe (hs : 0 ≤ s) (t : ℝ≥0) :
    (residualVar s t : ℝ) = (t:ℝ) / stretch s t := by
  simp [residualVar,stretch,Real.coe_toNNReal _ hs]

private lemma exponents {A T : ℝ} (r d z : ℝ)
    (hA : A = 1+r^2*T) (ha : 0 < A) (ht : 0 < T) :
    -z^2/(2*T) + -(d-r*z)^2/2 =
      -(d/√A)^2/2 + -(z-r*T*d/A)^2/(2*(T/A)) := by
  rw [div_pow,Real.sq_sqrt ha.le]
  field_simp
  rw [hA]
  ring

private lemma scales {A T : ℝ} (ha : 0 < A) (ht : 0 < T) :
    (√(2*π*T))⁻¹ * (√(2*π))⁻¹ =
      (√(2*π))⁻¹ / √A * (√(2*π*(T/A)))⁻¹ := by
  rw [← mul_div_assoc,Real.sqrt_div (by positivity)]
  field_simp


/-- The joint likelihood separates into a reduced channel and a Gaussian in the
added noise variable. -/
lemma factor (hs : 0 ≤ s) (ht : 0 < t) (x y z : ℝ) :
    gaussianPDFReal 0 t z * K s (x+z) y =
      K (reduced s t) x (y/√(stretch s t)) / √(stretch s t) *
        gaussianPDFReal (drift s t x y) (residualVar s t) z := by
  have ha := stretch_pos hs t
  have ht' := NNReal.coe_pos.mpr ht
  have he : y - √s*(x+z) = (y-√s*x)-√s*z := by ring
  have hu : y / √(stretch s t) - √(reduced s t)*x = (y-√s*x) / √(stretch s t) := by
    rw [reduced, Real.sqrt_div hs]
    ring
  have hA : stretch s t = 1+(√s)^2*t := by rw [Real.sq_sqrt hs]; rfl
  rw [K_eq,K_eq,gaussianPDFReal,gaussianPDFReal,residualVar_coe hs,sub_zero,he,hu]
  unfold drift
  rw [mul_mul_mul_comm, ← Real.exp_add, scales ha ht',
    exponents (√s) (y-√s*x) z hA ha ht', Real.exp_add]
  ring

lemma drift_center (hs : 0 ≤ s) (t : ℝ≥0) (x y v : ℝ) :
    drift s t x y + (x-v) = (x-offset s t y v)/stretch s t := by
  have ha := stretch_pos hs t
  unfold drift offset
  field_simp
  unfold stretch
  linear_combination -t*x * Real.sq_sqrt hs


lemma conditional (hs : 0 ≤ s) (t : ℝ≥0) (x y v : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, K s (x+z) y * f (x+z-v) ∂gaussianReal 0 t) =
      K (reduced s t) x (y/√(stretch s t)) / √(stretch s t) *
        ∫ u, f u ∂gaussianReal ((x-offset s t y v)/stretch s t) (residualVar s t) := by
  rw [← drift_center hs t x y v,← gaussianReal_map_add_const (x-v),
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  rcases eq_or_lt_of_le (zero_le t) with ht|ht
  · subst t
    simp [gaussianReal_zero_var,stretch,reduced,drift,residualVar]
  have hv : 0 < residualVar s t := by unfold residualVar; positivity
  rw [integral_gaussianReal_eq_integral_smul ht.ne',
    integral_gaussianReal_eq_integral_smul hv.ne',← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc,factor hs ht,show x+z-v = z+(x-v) by ring,mul_assoc]

end Conditioning

end Heat

end MMSE
