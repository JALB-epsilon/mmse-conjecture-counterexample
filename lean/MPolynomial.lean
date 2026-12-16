import MPolynomialWindow

/-! # Polynomial resolution at an isolated minimum distance -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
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

/-- Equivalence at every polynomial accuracy, with a finite test
for a reference having finitely many different nearest-neighbor labels. -/
theorem polynomial_resolution (hd : 0 < d) (hδ : 0 < δ) (hl : δ ≤ d) (hu : d < 2*δ)
    (H : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → d ≤ y-x)
    (J : ∀ x ∈ ν.support, ∀ y ∈ ν.support, x < y → d ≤ y-x)
    (hm : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → y-x < 2*δ → y-x = d)
    (hn : ∀ x ∈ ν.support, ∀ y ∈ ν.support, x < y → y-x < 2*δ → y-x = d) :
    let E := fun (ρ : Measure ℝ) (n : ℕ) =>
      ∑' e : ↥{z : ℝ × ℝ | z.1 ∈ ρ.support ∧ z.2 ∈ ρ.support ∧ z.1 < z.2 ∧
          z.2-z.1 < 2*δ},
        let p := ρ.real {e.val.1}
        let q := ρ.real {e.val.2}
        (e.val.2-e.val.1)*√(p*q)*Real.log (p/q)^(2*n)
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    let Δ := fun (j : ℕ) (s : ℝ) => s^j*√s*Real.exp (s*(d^2/8))*(f s-g s)
    (∀ k : ℕ,
      ((∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, |Δ k s| < ε) ↔
        (∀ i ≤ k, E μ i = E ν i)) ∧
      (Tendsto (Δ k) atTop (𝓝 0) ↔ (∀ i ≤ k, E μ i = E ν i))) ∧
    (∀ L : Finset ℝ, (∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → y-x = d →
        Real.log (μ.real {x}/μ.real {y}) ^ 2 ∈ L) →
      ((∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, |Δ (2*L.card) s| < ε) ↔
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, |f s-g s| ≤ C*Real.exp (-s*((2*δ)^2/8)))) := by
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
  rw [hf,hg]
  let R := U.mix hδ
  let S := V.mix hδ
  let Δ (k : ℕ) (s : ℝ) := resolutionFactor k d s * (mmse μ s-mmse ν s)
  change (∀ k : ℕ,
    (returnsZero (Δ k) ↔ ∀ i ≤ k, R.evenMoment i = S.evenMoment i) ∧
    (Tendsto (Δ k) atTop (𝓝 0) ↔ ∀ i ≤ k, R.evenMoment i = S.evenMoment i)) ∧
    (∀ L : Finset ℝ, (∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → y-x = d →
      Real.log (μ.real {x}/μ.real {y}) ^ 2 ∈ L) →
      (returnsZero (Δ (2*L.card)) ↔ allExp (mmse μ) (mmse ν) (rate (2*δ))))
  refine ⟨fun k => ?_,fun L hL => ?_⟩
  · have h1 := moments_of_window hi hj U V hδ hd hu hm' hn' (k:=k)
    have h2 := window_of_moments hi hj U V hδ hd hu hm' hn' (k:=k)
    exact ⟨⟨h1,fun hh => returnsZero.of_limit (h2 hh)⟩,
      ⟨fun hh => h1 (returnsZero.of_limit hh),h2⟩⟩
  · constructor
    · intro hsmall
      have he := moments_of_window hi hj U V hδ hd hu hm' hn' (k:=2*L.card) hsmall
      have h := Mixture.labels_of_truncation (L:=L) (U.strip hδ) (V.strip hδ)
        (fun e => hL _ (Edge.left e) _ (Edge.right e) (Edge.ordered e) (hm' e)) he
      exact labels_all hi hj U V hδ hm' hn' h
    · rintro ⟨C,_,hb⟩
      apply returnsZero.of_limit
      apply tiny (T:=rate (2*δ)) (a:=d) (j:=2*L.card) (C:=C) (f:=fun s => mmse μ s-mmse ν s)
        _ (rate_increasing hd hu)
      filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
      exact hb s hs


end MMSE
