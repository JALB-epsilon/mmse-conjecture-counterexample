import MDoubling

/-! # Sharp limits of identification from approximate samples -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}

/-- Any finite input has a competitor with twice as many sites whose error
curve is strictly greater, with an arbitrarily large exponential rate of agreement. -/
theorem arbitrary_precision (hμ : μ.support.Finite) (hT : 0 < T) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.support.Finite ∧
      ν.support.ncard = 2*μ.support.ncard ∧ μ.support.ncard < ν.support.ncard ∧
      let f := (fun s : ℝ => ∫ ω : ℝ × ℝ, (ω.1-(μ.prod (gaussianReal 0 1))[Prod.fst | MeasurableSpace.comap
        (fun w : ℝ × ℝ => √s*w.1+w.2) inferInstance] ω)^2 ∂(μ.prod (gaussianReal 0 1)))
      let g := (fun s : ℝ => ∫ ω : ℝ × ℝ, (ω.1-(ν.prod (gaussianReal 0 1))[Prod.fst | MeasurableSpace.comap
        (fun w : ℝ × ℝ => √s*w.1+w.2) inferInstance] ω)^2 ∂(ν.prod (gaussianReal 0 1)))
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, 0 < g s-f s ∧ g s-f s ≤ C*Real.exp (-s*T) := by
  obtain ⟨ν,hν,hf,hcard,C,hC,h⟩ := doubling (μ:=μ) hμ.coe_toFinset.symm hT
  haveI := hν
  have hp : 0 < μ.support.ncard :=
    (Set.ncard_pos hμ).mpr (Measure.nonempty_support (NeZero.ne μ))
  refine ⟨ν,hν,hf,hcard,by omega,C,hC,fun s hs => ?_⟩
  have hu := h s hs
  rw [←((canonical (finite_second hf)).formula s).2,
      ←((canonical (finite_second hμ)).formula s).2] at hu
  exact hu


end MMSE
