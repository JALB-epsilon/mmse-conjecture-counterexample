import NMixturePublic
import NHeatFailure
import AXNine

/-! # Disproof and finite identification in the scalar Gaussian channel -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open SamplingLaw Heat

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

/-- A finite reference law is determined up to congruence by infinitely
many MMSE observations, infinitely many heat-flow entropies or a flat
difference along one positive null sequence. The competitor may be
compactly supported or a finite mixture of Gaussian laws. -/
theorem finite_reference (hμ : μ.support.Finite) :
    let K := fun ρ : Measure ℝ => IsCompact ρ.support ∨
      ∃ (m : ℕ) (w x : Fin m → ℝ) (b : Fin m → ℝ≥0),
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        ρ = ∑ i, ENNReal.ofReal (w i) • gaussianReal (x i) (b i)
    K ν →
    let D := fun (ρ : Measure ℝ) (u y : ℝ) =>
      ∫ x, gaussianPDFReal x u.toNNReal y ∂ρ
    let H := fun (ρ : Measure ℝ) (u : ℝ) =>
      -∫ y, D ρ u y * Real.log (D ρ u y)
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ({s : ℝ | 0 < s ∧ f s = g s}.Infinite ∨
      (∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ n : ℕ, Tendsto (fun k => (f (u k) - g (u k))/(u k)^n) atTop (𝓝 0)) ∨ {u : ℝ | 0 < u ∧ H μ u = H ν u}.Infinite) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  intro K hk
  have hi := finite_second hμ
  obtain ⟨hj,⟨S⟩⟩ : Integrable (fun x : ℝ => x^2) ν ∧ Nonempty (Representation ν) := by
    rcases hk with h|⟨m,w,x,b,hp,ht,he⟩
    · exact ⟨CompactLaw.compact_int h (by fun_prop), compact_representation h⟩
    · rw [he]
      let B : Mix m := ⟨w,x,b,hp,ht⟩
      exact ⟨B.second,⟨B.representation⟩⟩
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  intro D H f g
  constructor
  · intro h
    have he : {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Infinite := by
      rcases h with h|⟨u,hu,ht,h⟩|h
      · exact h
      · have hl : Filter.map u atTop ≤ 𝓝[>] (0:ℝ) :=
          tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hu⟩
        obtain ⟨R⟩ := compact_representation hμ.isCompact
        exact Mix.infinite_of_flat R S hl (fun k => tendsto_map'_iff.mpr (h k))
      · exact mmse_infinite_of_entropy hi hj h
    rcases hk with h|⟨m,w,x,b,hp,ht,hl⟩
    · exact compact_infinite hμ h he
    · let T : Mix m := ⟨w,x,b,hp,ht⟩
      rw [hl] at he ⊢
      exact (T.finite_infinite hμ he).2
  · intro hc
    exact Or.inl ((Set.Ioi_infinite (0:ℝ)).mono fun s hs =>
      ⟨hs,congrFun (finite_invariant hμ hc) s⟩)

end MMSE
