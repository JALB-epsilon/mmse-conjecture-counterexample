import NRVariance
import NTransfer
import NMRepresentation

/-! # Recovery of the minimum variance from sparse samples -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Mix

/-- Equality at infinitely many positive parameters identifies any existing
high-signal limits of the two scaled MMSE curves. -/
lemma dimension_eq_of_infinite {μ ν : Measure ℝ} {p q : ℝ}
    (R : Representation μ) (S : Representation ν)
    (hp : Tendsto (fun s => s * mmse μ s) atTop (𝓝 p))
    (hq : Tendsto (fun s => s * mmse ν s) atTop (𝓝 q))
    (h : {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite) :
    p = q := by
  refine tendsto_nhds_unique_of_frequently_eq hp hq ?_
  by_cases hb : BddAbove {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}
  · exact ((eventually_gt_atTop (0:ℝ)).mono fun s hs =>
      congrArg (s * ·) (R.bounded_eq S h hb s hs)).frequently
  apply frequently_atTop'.mpr
  intro x
  obtain ⟨s,⟨_,he⟩,hs⟩ := not_bddAbove_iff.mp hb x
  exact ⟨s,hs,congrArg (s * ·) he⟩

lemma infinite_of_flat {μ ν : Measure ℝ} (R : Representation μ) (S : Representation ν)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] (0:ℝ))
    (h : ∀ n : ℕ, Tendsto (fun s => (mmse μ s - mmse ν s)/s^n) l (𝓝 0)) :
    {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite :=
  (Ioi_infinite (0:ℝ)).mono fun s hs => ⟨hs,R.flat_global S hl h s hs⟩

variable {m n : ℕ} (A : Mix m) (B : Mix n) {a : ℝ≥0}

lemma varianceMass_of_infinite (ha : ∀ i, a ≤ A.b i) (hb : ∀ j, a ≤ B.b j)
    (h : {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite) :
    A.varianceMass a = B.varianceMass a := by
  have he := dimension_eq_of_infinite (A.residual a).representation
    (B.residual a).representation (A.residual_dimension ha)
    (B.residual_dimension hb) (A.infinite_residual B ha hb h)
  linarith

private lemma minVariance_ge_of_infinite
    (h : {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite) :
    B.minVariance ≤ A.minVariance := by
  by_contra! ht
  have he := A.varianceMass_of_infinite B A.minVariance_le
    (fun i => ht.le.trans (B.minVariance_le i)) h
  exact A.varianceMass_pos.ne' (he.trans (B.varianceMass_zero ht))

/-- Infinitely many exact samples identify both the smallest component variance
and the total weight of the components attaining it. -/
theorem minimum_infinite
    (h : {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite) :
    A.minVariance = B.minVariance ∧
      A.varianceMass A.minVariance = B.varianceMass B.minVariance := by
  have he := le_antisymm
    (B.minVariance_ge_of_infinite A (h.mono fun _ hs => ⟨hs.1,hs.2.symm⟩))
    (A.minVariance_ge_of_infinite B h)
  refine ⟨he,?_⟩
  rw [← he]
  exact A.varianceMass_of_infinite B A.minVariance_le
    (fun i => he.le.trans (B.minVariance_le i)) h

/-- Flat agreement on a single nontrivial right filter at zero gives the same
minimum variance and the same total weight there. -/
theorem minimum_flat {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] (0:ℝ))
    (h : ∀ k : ℕ, Tendsto (fun s => (mmse A.law s - mmse B.law s)/s^k) l (𝓝 0)) :
    A.minVariance = B.minVariance ∧
      A.varianceMass A.minVariance = B.varianceMass B.minVariance :=
  A.minimum_infinite B (infinite_of_flat A.representation B.representation hl h)

/-- A positive minimum variance turns even an unbounded infinite sample set
into a bounded one after removal of the common Gaussian component. -/
theorem positive_eq (ha : 0 < A.minVariance)
    (h : {s : ℝ | 0 < s ∧ mmse A.law s = mmse B.law s}.Infinite) :
    ∀ s : ℝ, 0 < s → mmse A.law s = mmse B.law s := by
  let a := A.minVariance
  have hp : (0:ℝ) < a := ha
  have hb : ∀ i, a ≤ B.b i :=
    fun i => (A.minimum_infinite B h).1.le.trans (B.minVariance_le i)
  have hi := A.infinite_scaled B a h
  have he := (A.residual a).representation.subset_eq (B.residual a).representation hi
  have hr : ∀ s > 0, mmse (A.residual a).law s = mmse (B.residual a).law s := by
    apply he
    · refine ⟨1 / (a:ℝ),?_⟩
      rintro _ ⟨s,⟨hs,_⟩,rfl⟩
      exact (div_le_div_iff₀ (by positivity) hp).mpr (by linarith)
    · rintro _ ⟨s,⟨hs,_⟩,rfl⟩
      positivity
    · rintro _ ⟨s,⟨hs,hs'⟩,rfl⟩
      exact (A.residual_iff B A.minVariance_le hb hs).mp hs'
  intro s hs
  exact (A.residual_iff B A.minVariance_le hb hs).mpr (hr _ (by positivity))

end Mix

end SamplingLaw

end MMSE
