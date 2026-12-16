import NCompact

/-! # Conditional expectations and the finite-reference theorem -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open SamplingLaw

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

variable (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
include hX hZ hx hz hind

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {Y W : Ξ → ℝ}
    (hY : Measurable Y) (hW : Measurable W)
    (hy : HasLaw Y ν Q) (hw : HasLaw W (gaussianReal 0 1) Q) (hind' : IndepFun Y W Q)
include hY hW hy hw hind'

/-- A finite law is identified among compactly supported competitors by
an arbitrary infinite schedule, or by flat agreement on one null sequence. -/
theorem finite_compact_iff (hμ : μ.support.Finite) (hk : IsCompact ν.support)
    (S : Set ℝ) (hS : S.Infinite) (hp : S ⊆ Ioi 0) :
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    let C := ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x)
    ((∀ s ∈ S, f s = g s) ↔ C) ∧ ((∀ s > 0, f s = g s) ↔ C) ∧
    ((∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ n : ℕ, Tendsto (fun k => (f (u k) - g (u k))/(u k)^n) atTop (𝓝 0)) ↔ C) := by
  have hi := finite_second hμ
  have hj : Integrable (fun x : ℝ => x^2) ν := CompactLaw.compact_int hk (by fun_prop)
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  refine ⟨compact_samples hμ hk hS hp, compact_samples hμ hk
    (Set.Ioi_infinite (0:ℝ)) (Subset.refl _), ?_⟩
  constructor
  · rintro ⟨u,hu,ht,h⟩
    have hl : Filter.map u atTop ≤ 𝓝[>] (0:ℝ) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hu⟩
    have hlim : ∀ n : ℕ, Tendsto (fun s => (mmse μ s - mmse ν s)/s^n)
        (Filter.map u atTop) (𝓝 0) := fun n => tendsto_map'_iff.mpr (h n)
    exact compact_flat hμ hk hl hlim
  · intro hc
    refine ⟨fun k => 1 / ((k:ℝ)+1), fun k => by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun n => ?_⟩
    simp [finite_invariant hμ hc]

end MMSE
