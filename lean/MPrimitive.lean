import MCut

/-! # The square-root singularity at a spectral threshold -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

def radius (c x : ℝ) := √(2*(x-c))
def primitive (a r s u : ℝ) := 2*∫ t in (0:ℝ)..u, spec a r s t

lemma radius_bound (c x : ℝ) (ht : 0 ≤ t) :
    |radius c (x+t^2/2)-radius c x| ≤ t := by
  have hl : radius c x ≤ radius c (x+t^2/2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add]
  have hp : 0 ≤ radius c x := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hu : 2*(x-c) ≤ (radius c x)^2 := by
    rcases le_total 0 (2*(x-c)) with h|h
    · rw [radius,Real.sq_sqrt h]
    exact h.trans (sq_nonneg _)
  nlinarith

lemma radius_start (c : ℝ) (ht : 0 ≤ t) : radius c (c+t^2/2) = t := by
  rw [radius,show 2*(c+t^2/2-c) = t^2 by ring,Real.sqrt_sq ht]

lemma spec_even (a r s t : ℝ) : spec a r s (-t) = spec a r s t := by
  rw [spec,level_neg,wave_neg]
  rfl

lemma spec_small (hs : 0 < s) (a r t : ℝ) : ‖spec a r s t‖ ≤ kappa 0 := by
  rw [Real.norm_eq_abs]
  apply (spec_bound hs a r t).trans
  exact mul_le_of_le_one_left kappa_pos.le
    (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hs.le (sq_nonneg t)]))

lemma partial_eq (a r s x : ℝ) :
    partialSpec a r s x = primitive a r s (radius (rate a) x) := by
  let u := radius (rate a) x
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hb : band a x = Ioo (-u) u := by
    ext t
    change rate a+t^2/2 < x ↔ -u < t ∧ t < u
    rw [←abs_lt]
    unfold u radius
    rw [Real.lt_sqrt (abs_nonneg _),sq_abs]
    constructor <;> intro h <;> linarith
  have hf := spec_cont a r s
  have he : (∫ t in -u..0, spec a r s t) = ∫ t in (0:ℝ)..u, spec a r s t := by
    simpa only [neg_zero,spec_even] using
      (intervalIntegral.integral_comp_neg (a:=0) (b:=u) (spec a r s)).symm
  rw [partialSpec,hb,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le (show -u ≤ u by linarith),
    ←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-u) 0)
      (hf.intervalIntegrable _ _),he,←two_mul]
  rfl

lemma primitive_deriv (a r s u : ℝ) :
    HasDerivAt (primitive a r s) (2*spec a r s u) u := by
  have h := spec_cont a r s
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 u)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_mul 2

lemma primitive_lip (hs : 0 < s) (a r u v : ℝ) :
    |primitive a r s u-primitive a r s v| ≤ 2*kappa 0*|u-v| := by
  have h := spec_cont a r s
  have hh : (∫ t in (0:ℝ)..u, spec a r s t)-(∫ t in (0:ℝ)..v, spec a r s t) =
      ∫ t in v..u, spec a r s t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable 0 v) (h.intervalIntegrable v u) (μ:=volume)]
  rw [primitive,primitive,←mul_sub,hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => spec_small hs _ _ _)


end MMSE
