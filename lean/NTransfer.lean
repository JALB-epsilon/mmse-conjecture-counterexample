import NWEq

/-! # Bounded infinite samples determine the positive MMSE curve -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace Representation

variable {μ ν : Measure ℝ}

theorem subset_eq (R : Representation μ) (S : Representation ν) {E : Set ℝ}
    (he : E.Infinite) (hb : BddAbove E) (hp : ∀ s ∈ E, 0 < s)
    (h : ∀ s ∈ E, mmse μ s = mmse ν s) : ∀ s > 0, mmse μ s = mmse ν s := by
  by_cases h₀ : ∃ᶠ s : ℝ in 𝓝[>] 0, s ∈ E
  · haveI : (𝓝[>] (0:ℝ) ⊓ 𝓟 E).NeBot := frequently_iff_neBot.mp h₀
    apply R.flat_global S (l:=𝓝[>] (0:ℝ) ⊓ 𝓟 E) inf_le_left
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [show ∀ᶠ s in 𝓝[>] (0:ℝ) ⊓ 𝓟 E, s ∈ E from
      (inf_le_right : 𝓝[>] (0:ℝ) ⊓ 𝓟 E ≤ 𝓟 E) (mem_principal.mpr (Subset.rfl))] with s hs
    simp [h s hs]
  obtain ⟨a,ha,he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (not_frequently.mp h₀)
  obtain ⟨b,hb⟩ := hb
  have hsub : E ⊆ Icc a b := fun s hs =>
    ⟨le_of_not_gt fun ht => he' (show s ∈ Ioo 0 a from ⟨hp s hs,ht⟩) hs,hb hs⟩
  obtain ⟨x,hx,hacc⟩ := he.exists_accPt_of_subset_isCompact isCompact_Icc hsub
  have hf : ∃ᶠ s : ℝ in 𝓝[≠] x, s ∈ E := frequently_iff_neBot.mpr hacc
  have A : AnalyticOnNhd ℝ (mmse μ) (Ioi 0) := fun _ hs => R.analytic hs
  have B : AnalyticOnNhd ℝ (mmse ν) (Ioi 0) := fun _ hs => S.analytic hs
  exact fun _ hs => A.eqOn_of_preconnected_of_frequently_eq B isPreconnected_Ioi
    (show x ∈ Ioi 0 from ha.trans_le hx.1) (hf.mono h) hs

theorem bounded_eq (R : Representation μ) (S : Representation ν)
    (h : {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite)
    (hb : BddAbove {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}) :
    ∀ s > 0, mmse μ s = mmse ν s :=
  R.subset_eq S h hb (fun _ hs => hs.1) (fun _ hs => hs.2)

end Representation

end SamplingLaw

end MMSE
