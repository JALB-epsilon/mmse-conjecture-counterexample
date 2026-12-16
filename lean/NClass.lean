import NPublic
import NRMixture

/-! # Transfer of sparse observations to every positive ratio -/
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

/-- For compact inputs and finite Gaussian mixtures, flat agreement on a
positive null sequence or exact agreement on a bounded infinite schedule
determines every positive value of the MMSE. -/
theorem bounded_transfer :
    let K := fun ρ : Measure ℝ => IsCompact ρ.support ∨
      ∃ (m : ℕ) (w x : Fin m → ℝ) (b : Fin m → ℝ≥0),
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        ρ = ∑ i, ENNReal.ofReal (w i) • gaussianReal (x i) (b i)
    K μ → K ν →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ((∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ n : ℕ, Tendsto (fun k => (f (u k) - g (u k))/(u k)^n) atTop (𝓝 0)) ∨
      ∃ S : Set ℝ, S.Infinite ∧ BddAbove S ∧ S ⊆ Ioi 0 ∧ ∀ s ∈ S, f s = g s) →
    ∀ s > 0, f s = g s := by
  intro K hμ hν
  have lift : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], K ρ →
      Integrable (fun x : ℝ => x^2) ρ ∧ Nonempty (Representation ρ) := by
    rintro ρ _ (hc|⟨m,w,x,b,hp,ht,rfl⟩)
    · exact ⟨CompactLaw.compact_int hc (by fun_prop), compact_representation hc⟩
    · let A : Mix m := ⟨w,x,b,hp,ht⟩
      exact ⟨A.second,⟨A.representation⟩⟩
  obtain ⟨hi,⟨R⟩⟩ := lift μ hμ
  obtain ⟨hj,⟨T⟩⟩ := lift ν hν
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  dsimp only
  rintro (⟨u,hu,ht,h⟩|⟨S,he,hb,hp,h⟩)
  · have hl : Filter.map u atTop ≤ 𝓝[>] (0:ℝ) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hu⟩
    exact R.flat_global T hl (fun n => tendsto_map'_iff.mpr (h n))
  · exact R.subset_eq T he hb (fun _ hs => hp hs) h

end MMSE
