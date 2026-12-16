import NMBase
import VHIdentity

/-! # Removing a common Gaussian variance -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Mix

variable {m n : ℕ} (A : Mix m) (B : Mix n) {a : ℝ≥0}

/-- Subtract a common Gaussian variance. We use this only when the subtracted
variance does not exceed any component variance. -/
def residual (A : Mix m) (a : ℝ≥0) : Mix m :=
  { A with b := fun i => A.b i - a }

/-- The finite distribution of the means, including their original weights. -/
def mixing (A : Mix m) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (A.w i) • Measure.dirac (A.x i)

lemma mixing_finite : A.mixing.support.Finite := by
  have h := Set.finite_range A.x
  refine h.subset (Measure.support_subset_of_isClosed h.isClosed ?_)
  change A.mixing (Set.range A.x)ᶜ = 0
  rw [mixing, Measure.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply,
    indicator_of_notMem (by simp)]
  exact smul_zero _

lemma residual_mixing (ha : ∀ i, A.b i = a) : (A.residual a).law = A.mixing := by
  simp [residual, law, mixing, ha, gaussianReal_zero_var]

lemma law_mixing (ha : ∀ i, A.b i = 0) : A.law = A.mixing := by
  simp [law, mixing, ha, gaussianReal_zero_var]

instance mixing_probability : IsProbabilityMeasure A.mixing := by
  constructor
  simp only [mixing, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (A.pos i).le), A.total, ENNReal.ofReal_one]

lemma law_residual (ha : ∀ i, a ≤ A.b i) :
    A.law = Heat.smooth (A.residual a).law a := by
  have hfin (S : Finset (Fin m)) : SFinite
      (∑ i ∈ S, ENNReal.ofReal (A.w i) • gaussianReal (A.x i) (A.b i - a)) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; infer_instance
    | @insert i S hi ih => rw [Finset.sum_insert hi]; infer_instance
  have he (S : Finset (Fin m)) :
      (∑ i ∈ S, ENNReal.ofReal (A.w i) • gaussianReal (A.x i) (A.b i)) =
      (∑ i ∈ S, ENNReal.ofReal (A.w i) • gaussianReal (A.x i) (A.b i - a)) ∗
        gaussianReal 0 a := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      haveI := hfin S
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_conv,
        Measure.conv_smul_left, gaussianReal_conv_gaussianReal, add_zero,
        tsub_add_cancel_of_le (ha i), ih]
  exact he Finset.univ

lemma law_smooth (ha : ∀ i, A.b i = a) : A.law = Heat.smooth A.mixing a := by
  rw [A.law_residual (fun i => (ha i).ge), A.residual_mixing ha]

lemma residual_iff (ha : ∀ i, a ≤ A.b i) (hb : ∀ j, a ≤ B.b j)
    {s : ℝ} (hs : 0 < s) :
    mmse A.law s = mmse B.law s ↔
      mmse (A.residual a).law (s/(1+s*a)) = mmse (B.residual a).law (s/(1+s*a)) := by
  rw [A.law_residual ha, B.law_residual hb,
    Heat.mmse_smooth (A.residual a).second a hs.le,
    Heat.mmse_smooth (B.residual a).second a hs.le, add_right_inj,
    div_left_inj' (by positivity : (1+s*(a:ℝ))^2 ≠ 0)]

lemma infinite_scaled (a : ℝ≥0)
    (h : {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite) :
    ((fun s : ℝ => s/(1+s*a)) '' {s | 0 < s ∧ mmse A.law s = mmse B.law s}).Infinite := by
  refine h.image ?_
  rintro s ⟨hs,_⟩ t ⟨ht,_⟩ hst
  have hu := (div_eq_div_iff (by positivity : 1+s*(a:ℝ) ≠ 0)
    (by positivity : 1+t*(a:ℝ) ≠ 0)).mp hst
  linarith

/-- The effective signal parameter is injective on the positive axis, so
removing common Gaussian noise preserves infinitely many exact samples. -/
lemma infinite_residual (ha : ∀ i, a ≤ A.b i) (hb : ∀ j, a ≤ B.b j)
    (h : {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite) :
    {s : ℝ | 0 < s ∧ mmse (A.residual a).law s = mmse (B.residual a).law s}.Infinite := by
  refine (A.infinite_scaled B a h).mono ?_
  rintro _ ⟨s,⟨hs,he⟩,rfl⟩
  exact ⟨by positivity,(A.residual_iff B ha hb hs).mp he⟩

end Mix

end SamplingLaw

end MMSE
