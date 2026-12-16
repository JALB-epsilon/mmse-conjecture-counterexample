import HBSetup

/-! # The pair formula after rescaling the Gaussian observation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Horizon

namespace GapReduction

variable {S : Finset ℝ} {w : ℝ → ℝ} {p q c ε x z t l r L s : ℝ}

/-- Half squared distance from the site i to the rescaled observation t. -/
def phi (i t : ℝ) : ℝ := (t-i)^2 / 2

def amp (w : ℝ → ℝ) (s t i : ℝ) : ℝ := w i * Real.exp (-s * phi i t)

def flux (S : Finset ℝ) (w : ℝ → ℝ) (x z s t : ℝ) : ℝ :=
  Real.exp (-s * (phi x t + phi z t)) / ∑ i ∈ S, amp w s t i

def coeff (w : ℝ → ℝ) (x z : ℝ) := w x * w z * ((x-z)^2/2)

lemma amp_pos (hw : ∀ i ∈ S, 0 < w i) (s t : ℝ) (i : ℝ) (hi : i ∈ S) :
    0 < amp w s t i := mul_pos (hw i hi) (Real.exp_pos _)

lemma exp_phi (s i t : ℝ) : Real.exp (-s * phi i t) = heat s (t-i) := by
  rw [heat, phi, mul_div_assoc']

lemma flux_int (hw : ∀ i ∈ S, 0 < w i) (hx : x ∈ S) (z : ℝ) (hs : 0 < s) :
    Integrable (flux S w x z s) := by
  have hmeas : Measurable (flux S w x z s) := by unfold flux amp phi; fun_prop
  have hmaj : Integrable (fun t => Real.exp (-s * phi z t) / w x) := by
    simp only [exp_phi]
    exact ((heat_int hs).comp_sub_right z).div_const _
  apply hmaj.mono' hmeas.aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  have hle := Finset.single_le_sum (s := S) (f := amp w s t)
    (fun i hi => (amp_pos hw s t i hi).le) hx
  have ha := amp_pos hw s t x hx
  have hpos := ha.trans_le hle
  have hp := hw x hx
  rw [Real.norm_eq_abs,flux,abs_of_pos (div_pos (Real.exp_pos _) hpos)]
  calc
    _ ≤ Real.exp (-s * (phi x t + phi z t)) / amp w s t x :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le ha hle
    _ = _ := by
      rw [amp,mul_add,Real.exp_add]
      field_simp

private lemma energy_pairs (hw : ∀ i ∈ S, 0 < w i) (hne : S.Nonempty) :
    energy S w = ∑ x ∈ S, ∑ z ∈ S,
      (w x * (x^2) * w z + w x * (w z * z^2) - 2 * (w x * x) * (w z * z)) /
        (2 * ∑ i ∈ S, w i) := by
  have hp := Finset.sum_pos hw hne
  simp only [energy, at_formula, MMSE.center, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp
  ring

private lemma scaled_kernel (hs : 0 < s) (w : ℝ → ℝ) (i t : ℝ) :
    scores w s (√s*t) i = (√(2*π))⁻¹ * amp w s t i := by
  rw [scores, K_eq, ← mul_sub, mul_pow, Real.sq_sqrt hs.le, amp, phi]
  rw [show -(s * (t-i)^2)/2 = -s*((t-i)^2/2) by ring]
  ring

lemma risk_pairs (hw : ∀ i ∈ S, 0 < w i) (hne : S.Nonempty) (hs : 0 < s) (t : ℝ) :
    blockRisk S w s (√s*t) =
      (√(2*π))⁻¹ * ∑ x ∈ S, ∑ z ∈ S, coeff w x z * flux S w x z s t := by
  rw [blockRisk, energy_scale (amp_pos hw s t)
    (by positivity : 0 < (√(2*π))⁻¹) (fun i _ => scaled_kernel hs w i t),
    energy_pairs (amp_pos hw s t) hne]
  have hp := Finset.sum_pos (amp_pos hw s t) hne
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [flux,coeff,mul_add (-s),Real.exp_add]
  field_simp
  simp only [amp]
  ring_nf

lemma block_pairs (hw : ∀ i ∈ S, 0 < w i) (hne : S.Nonempty) (hs : 0 < s) :
    blockMM S w s = (√(2*π))⁻¹ * ∑ x ∈ S, ∑ z ∈ S,
      coeff w x z * (√s * ∫ t, flux S w x z s t) := by
  have hv : 0 < √s := Real.sqrt_pos.mpr hs
  have scale : blockMM S w s = √s * ∫ t, blockRisk S w s (√s*t) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hv), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul, blockMM]
  let F := fun x z t => coeff w x z * flux S w x z s t
  have hi (x : ℝ) (hx : x ∈ S) (z : ℝ) (_ : z ∈ S) : Integrable (F x z) :=
    (flux_int hw hx z hs).const_mul _
  have hI (x : ℝ) (hx : x ∈ S) : Integrable (fun t => ∑ z ∈ S, F x z t) :=
    integrable_finset_sum S (hi x hx)
  rw [scale]
  simp only [risk_pairs hw hne hs, integral_const_mul]
  rw [integral_finset_sum S hI, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [integral_finset_sum S (hi x hx), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show F x z = fun t => coeff w x z * flux S w x z s t from rfl,
    integral_const_mul, mul_left_comm]

end GapReduction

end Horizon

end MMSE
