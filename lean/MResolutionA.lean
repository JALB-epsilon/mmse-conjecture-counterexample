import MUnboundedA

/-! # Weighted distance data and the rate of the first discrepancy -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B T : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

variable (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
    (hi : Integrable (fun x : ℝ => x^2) μ)
include hX hZ hx hz hind hi

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {Y W : Ξ → ℝ}
    (hY : Measurable Y) (hW : Measurable W)
    (hy : HasLaw Y ν Q) (hw : HasLaw W (gaussianReal 0 1) Q) (hind' : IndepFun Y W Q)
    (hj : Integrable (fun x : ℝ => x^2) ν)
include hY hW hy hw hind' hj

/-- Exponential accuracy above an isolated first distance determines the
entire symmetric log-ratio measure, counting repeated labels with their weights. -/
theorem first_resolution (hd : 0 < d) (hδ : 0 < δ) (hl : δ ≤ d) (hu : d < 2*δ)
    (H : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → d ≤ y-x)
    (J : ∀ x ∈ ν.support, ∀ y ∈ ν.support, x < y → d ≤ y-x)
    (hm : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → y-x < 2*δ → y-x = d)
    (hn : ∀ x ∈ ν.support, ∀ y ∈ ν.support, x < y → y-x < 2*δ → y-x = d)
    (ht : d^2/8 < T) (hT : T ≤ (2*δ)^2/8) :
    let E := fun (ρ : Measure ℝ) =>
      Measure.sum fun e : ↥{z : ℝ × ℝ | z.1 ∈ ρ.support ∧ z.2 ∈ ρ.support ∧ z.1 < z.2 ∧
          z.2-z.1 < 2*δ} =>
        let p := ρ.real {e.val.1}
        let q := ρ.real {e.val.2}
        ENNReal.ofReal ((e.val.2-e.val.1)*√(p*q)) •
          (Measure.dirac (Real.log (p/q)) + Measure.dirac (-Real.log (p/q)))
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    ((∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ s : ℝ in atTop, |f s-g s| ≤ C*Real.exp (-s*T)) ↔ E μ = E ν) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, |f s-g s| ≤ C*Real.exp (-s*((2*δ)^2/8))) ↔ E μ = E ν) ∧
    (E μ ≠ E ν →
      (∀ᶠ s : ℝ in atTop, f s ≠ g s) ∧
      Tendsto (fun s : ℝ => -Real.log |f s-g s|/s) atTop (𝓝 (d^2/8))) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  have H' : Spaced μ d := H
  have J' : Spaced ν d := J
  let U := H'.weaken hl
  let V := J'.weaken hl
  have hm' : SingleLength μ d δ := fun e => hm _ (Edge.left e) _ (Edge.right e)
    (Edge.ordered e) (Edge.short e)
  have hn' : SingleLength ν d δ := fun e => hn _ (Edge.left e) _ (Edge.right e)
    (Edge.ordered e) (Edge.short e)
  let L := (U.mix hδ).labels
  let R := (V.mix hδ).labels
  rw [hf,hg]
  change (closeExp (mmse μ) (mmse ν) T ↔ L = R) ∧
    (allExp (mmse μ) (mmse ν) (rate (2*δ)) ↔ L = R) ∧
    (L ≠ R → _)
  have hlr (h : L = R) := labels_all hi hj U V hδ hm' hn' h
  have hr (h : closeExp (mmse μ) (mmse ν) T) : L = R :=
    Mixture.labels_eq (h.osc hi hj U V hδ hd hu hm' hn' ht)
  exact ⟨⟨hr,fun h => ((hlr h).mono hT).often⟩,⟨fun h => hr (h.mono hT).often,hlr⟩,
    fun h => different_labels hi hj H' J' hd hδ hl hu hm' hn' h⟩


end MMSE
