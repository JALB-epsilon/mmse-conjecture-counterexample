import NPublic
import VEEquality

/-! # Heat-flow entropy as conditional mean squared error -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Heat SamplingLaw

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Equal differential entropies at infinitely many heat times identify the
finite reference, even against a compactly supported law. -/
theorem finite_compact_entropy (hμ : μ.support.Finite) (hk : IsCompact ν.support)
    (S : Set ℝ) (hS : S.Infinite) (hp : S ⊆ Ioi 0) :
    let D := fun (ρ : Measure ℝ) (u y : ℝ) =>
      ∫ x, gaussianPDFReal x u.toNNReal y ∂ρ
    let H := fun (ρ : Measure ℝ) (u : ℝ) =>
      -∫ y, D ρ u y * Real.log (D ρ u y)
    (∀ u ∈ S, H μ u = H ν u) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  have hi := finite_second hμ
  have hj : Integrable (fun x : ℝ => x^2) ν := CompactLaw.compact_int hk (by fun_prop)
  intro D H
  constructor
  · intro he
    apply compact_infinite hμ hk
    apply mmse_infinite_of_entropy hi hj
    exact hS.mono fun u hu => ⟨hp hu,he u hu⟩
  · intro hc u hu
    exact (mmse_iff_entropy hi hj).mp (fun s _ =>
      congrFun (finite_invariant hμ hc) s) u (hp hu)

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

/-- The integral of the difference of two conditional mean squared errors
is twice the corresponding heat-flow entropy difference. -/
theorem entropy_area (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) :
    let D := fun (ρ : Measure ℝ) (u y : ℝ) =>
      ∫ x, gaussianPDFReal x u.toNNReal y ∂ρ
    let H := fun (ρ : Measure ℝ) (u : ℝ) =>
      -∫ y, D ρ u y * Real.log (D ρ u y)
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∀ u > 0, Integrable (fun y => D μ u y * Real.log (D μ u y)) ∧
      Integrable (fun y => D ν u y * Real.log (D ν u y)) ∧
      H μ u - H ν u = (1/2 : ℝ) * ∫ s in (0 : ℝ)..(1/u), f s - g s) ∧
    ((∀ s > 0, f s = g s) ↔ (∀ u > 0, H μ u = H ν u)) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  exact ⟨fun _ hu => ⟨entropy_integrable hi hu,entropy_integrable hj hu,
    entropy_sub_eq_integral hi hj hu⟩,mmse_iff_entropy hi hj⟩

end MMSE
