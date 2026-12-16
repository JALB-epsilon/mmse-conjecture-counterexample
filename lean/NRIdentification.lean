import NRMinimum
import HFinite
import VAInvariant

/-! # Identification of a common-variance mixture against any finite Gaussian mixture -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Mix

variable {m n : ℕ} (A : Mix m) (B : Mix n) {a : ℝ≥0}

private lemma smooth_congruent {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : congruent μ ν) (a : ℝ≥0) :
    congruent (Heat.smooth μ a) (Heat.smooth ν a) := by
  obtain ⟨b,η,hη,he⟩ := h
  refine ⟨b,η,hη,?_⟩
  apply Measure.ext_of_charFun
  funext ξ
  rw [Heat.charFun_smooth, Heat.charFun_affine, Heat.charFun_smooth,
    Complex.ofReal_mul, mul_pow]
  have hη' : (η:ℂ)^2 = 1 := by rcases hη with rfl|rfl <;> norm_num
  rw [hη', one_mul, ← mul_assoc, he, Heat.charFun_affine]

lemma congruent_of_mixing (ha : ∀ i, A.b i = a) (hb : ∀ j, B.b j = a)
    (h : congruent A.mixing B.mixing) : congruent A.law B.law := by
  rw [A.law_smooth ha, B.law_smooth hb]
  exact smooth_congruent h a

lemma common_variance_of_infinite (ha : ∀ i, A.b i = a)
    (h : {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite) :
    ∀ j, B.b j = a := by
  obtain ⟨he,hm⟩ := A.minimum_infinite B h
  rw [← he, A.minVariance_eq ha, A.varianceMass_eq_one.mpr ha] at hm
  exact B.varianceMass_eq_one.mp hm.symm

/-- For a reference mixture with a common variance, arbitrary infinite positive
samples determine that variance and the discrete law of its means, up to
translation and reflection. The competitor may have arbitrary variances. -/
theorem common_infinite (ha : ∀ i, A.b i = a)
    (h : {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite) :
    (∀ j, B.b j = a) ∧ congruent A.mixing B.mixing ∧ congruent A.law B.law := by
  have hb := A.common_variance_of_infinite B ha h
  have hi := A.infinite_residual B (fun i => (ha i).ge) (fun j => (hb j).ge) h
  rw [A.residual_mixing ha, B.residual_mixing hb] at hi
  have hm := finite_law_infinite A.mixing_finite B.mixing_finite hi
  exact ⟨hb,hm,A.congruent_of_mixing B ha hb hm⟩

/-- The same identification follows from agreement to all algebraic orders
on a single right filter at zero. -/
theorem common_flat (ha : ∀ i, A.b i = a)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] (0:ℝ))
    (h : ∀ k : ℕ, Tendsto (fun s => (mmse A.law s - mmse B.law s)/s^k) l (𝓝 0)) :
    (∀ j, B.b j = a) ∧ congruent A.mixing B.mixing ∧ congruent A.law B.law :=
  A.common_infinite B ha (infinite_of_flat A.representation B.representation hl h)

end Mix

end SamplingLaw

end MMSE
