import NTransfer
import NCRepresentation
import HUniform

/-! # A finite input among compactly supported laws on any infinite set of positive ratios -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma frequently_of_infinite (R : Representation μ) (S : Representation ν)
    (h : {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite) :
    ∃ᶠ s in atTop, mmse μ s = mmse ν s := by
  by_cases hb : BddAbove {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}
  · exact ((eventually_gt_atTop (0:ℝ)).mono (R.bounded_eq S h hb)).frequently
  apply frequently_atTop'.mpr
  intro x
  obtain ⟨s,⟨_,he⟩,hs⟩ := not_bddAbove_iff.mp hb x
  exact ⟨s,hs,he⟩

theorem compact_infinite (hμ : μ.support.Finite) (hk : IsCompact ν.support)
    (h : {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite) : congruent μ ν := by
  obtain ⟨R⟩ := compact_representation hμ.isCompact
  obtain ⟨S⟩ := compact_representation hk
  have he := frequently_of_infinite R S h
  obtain ⟨d,hd,H⟩ := finite_separated hμ.coe_toFinset.symm
  have ha : closeExp (mmse μ) (mmse ν) (rate d) :=
    ⟨0,le_rfl,he.mono fun s hs => by simp [hs]⟩
  have hj : Integrable (fun x : ℝ => x^2) ν := CompactLaw.compact_int hk (by fun_prop)
  have J := ha.separated (finite_second hμ) hj H hd le_rfl
  exact finite_law_infinite hμ (J.compact_finite hd hk) h

theorem compact_samples (hμ : μ.support.Finite) (hk : IsCompact ν.support)
    {E : Set ℝ} (he : E.Infinite) (hp : E ⊆ Ioi 0) :
    (∀ s ∈ E, mmse μ s = mmse ν s) ↔ congruent μ ν := by
  constructor
  · intro h
    exact compact_infinite hμ hk (he.mono fun s hs => ⟨hp hs,h s hs⟩)
  · exact fun hc s _ => congrFun (finite_invariant hμ hc) s

theorem compact_flat (hμ : μ.support.Finite) (hk : IsCompact ν.support)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (h : ∀ n : ℕ, Tendsto (fun s => (mmse μ s - mmse ν s)/s^n) l (𝓝 0)) :
    congruent μ ν := by
  obtain ⟨R⟩ := compact_representation hμ.isCompact
  obtain ⟨S⟩ := compact_representation hk
  exact (compact_samples hμ hk (Set.Ioi_infinite (0 : ℝ)) (Subset.refl _)).mp
    (R.flat_global S hl h)

end SamplingLaw

end MMSE
