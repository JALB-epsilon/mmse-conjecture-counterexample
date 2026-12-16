import MApprox

/-! # One-sided identification for binary and uniform references -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d a b h t u : ℝ} {n m i j k : ℕ}
variable {T C δ r : ℝ}

lemma precise.progression (he : precise μ ν b h T) (hh : 0 < h)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (U : UniformGrid μ a d m) (ht : rate d < T) :
    (∀ s : ℝ, mmse μ s ≤ mmse ν s) ∧
    (∀ s : ℝ, mmse ν s ≤ mmse μ s → ∃ c : ℝ, ν = μ.map (fun x => c+x)) := by
  obtain ⟨δ,hδ,hl,hcut,hT⟩ := cutoff U.pos ht
  obtain ⟨J,hc,hw,_⟩ := he.recover hh hi hj U.pos U.runs.sep U.runs.labels hδ hl hcut hT
  have A : Runs μ d δ := ⟨U.runs.sep,U.pos,hδ,hl,hcut,narrow_of_common U.runs.labels hl⟩
  have B : Runs ν d δ := ⟨J,U.pos,hδ,hl,hcut,hc⟩
  have hp : 1-weight ν δ = (m:ℝ)⁻¹ := by
    rw [hw,←A.start_sum.tsum_eq,U.runs.start_sum.tsum_eq,U.edge_sum]
  constructor
  · intro s
    rw [U.formula hi s]
    exact (B.jensen hj U.length hp s).trans (integral_mono (B.revealed_int hj s)
      (risk_int hj s) (fun y => (B.allocation hj s y).2.1))
  intro s hs
  obtain ⟨a',ha,hp'⟩ := B.uniform_law hj U.length hp (hs.trans_eq (U.formula hi s))
  exact ⟨a'-a,U.shift (c:=a') ⟨U.pos,U.length,ha,hp'⟩⟩


end MMSE
