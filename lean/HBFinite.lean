import HBCuts

/-! # Reduction of finite MMSE expansion to gap and tail integrals -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Horizon

open GapReduction

lemma block_expand {S : Finset ℝ} {w : ℝ → ℝ}
    (hne : S.Nonempty) (hw : ∀ i ∈ S, 0 < w i)
    (halves : HalfExpansion) (tails : TailExpansion) :
    Expand (blockMM S w) := by
  let pair := fun x z s => coeff w x z * (√s * ∫ t, flux S w x z s t)
  have hpair (x : ℝ) (hx : x ∈ S) (z : ℝ) (hz : z ∈ S) : Expand (pair x z) :=
    (flux_expand halves tails hw hx hz).scale _
  have hrow (x : ℝ) (hx : x ∈ S) : Expand (fun s => ∑ z ∈ S, pair x z s) :=
    Expand.sum (hpair x hx)
  have hsum : Expand (fun s => ∑ x ∈ S, ∑ z ∈ S, pair x z s) :=
    Expand.sum (F := fun x s => ∑ z ∈ S, pair x z s) hrow
  exact (hsum.scale (√(2*π))⁻¹).congr fun _ hs =>
    (block_pairs hw hne (zero_lt_one.trans_le hs)).symm

/-- Expansion for a finite prior follows from the two normalized integral expansions. -/
theorem finite_expand {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ.support.Finite)
    (halves : HalfExpansion) (tails : TailExpansion) : Expand (mmse μ) := by
  have hs : μ.support = ↑hμ.toFinset := hμ.coe_toFinset.symm
  have hw := finite_mass hs
  exact (block_expand (support_ne hs) hw halves tails).congr fun s _ =>
    (mmse_block (finite_second hμ) hs hw s).symm

end Horizon

end MMSE
