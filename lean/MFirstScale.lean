import MLeading

/-! # Exact resolution at polynomial scales above an isolated gap -/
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

/-- A discrepancy within the leading exponential is resolved by the first unequal
even log-ratio moment. The weights in E include the common gap d. -/
theorem first_asymptotic (hd : 0 < d) (hδ : 0 < δ) (hl : δ ≤ d) (hu : d < 2*δ)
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
    ((∀ n, E μ n = E ν n) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, |f s-g s| ≤ C*Real.exp (-s*((2*δ)^2/8))) ∨
    (∃ j : ℕ, (∀ i < j, E μ i = E ν i) ∧ E μ j ≠ E ν j ∧
      Tendsto (fun s : ℝ => s^j*√s*Real.exp (s*(d^2/8))*(f s-g s)) atTop
        (𝓝 (√(π/2)*(-1:ℝ)^j/(d^(2*j)*2^j*j.factorial)*(E μ j-E ν j))) ∧
      ((∀ᶠ s : ℝ in atTop, f s < g s) ∨ (∀ᶠ s : ℝ in atTop, g s < f s))) := by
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
  by_cases he : R.labels = S.labels
  · left
    refine ⟨?_,labels_all hi hj U V hδ hm' hn' he⟩
    intro n
    change R.logMoment (2*n) = S.logMoment (2*n)
    apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℝ) ≠ 0))
    rw [←R.moment_even (U.strip hδ),←S.moment_even (V.strip hδ),Mixture.labels_iff.mp he]
  obtain ⟨j,he1,he2⟩ := Mixture.first (U.strip hδ) (V.strip hδ) he
  exact .inr ⟨j,he1,he2,gap_leading hi hj U V hδ hd hu hm' hn' he1,
    gap_order hi hj U V hδ hd hu hm' hn' he⟩


end MMSE
