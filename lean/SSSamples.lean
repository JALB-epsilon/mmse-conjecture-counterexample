import SSDimension

/-! # Almost every finite sampling design distinguishes bounded finite alphabets -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

/-- An exceptional null set independent of both input laws. The two supports
may have different cardinality bounds. -/
theorem generic_design {n m k : ℕ} (hk : 2*n+2*m < k) :
    ∀ᵐ t : Fin k → ℝ, (∀ i, 0 < t i) →
    ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.support.Finite → ν.support.Finite → μ.support.ncard ≤ n+1 → ν.support.ncard ≤ m+1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∀ i, f (t i) = g (t i)) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  filter_upwards [Sampling.simultaneous hk] with t ht
  intro hp μ ν _ _ hμ hν hm hn Ω _ P _ X Z Ξ _ Q _ Y W hX hZ hx hz hind hY hW hy hw hind'
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  constructor
  · exact ht hp μ ν hμ hν hm hn
  exact fun hc i => congrFun (finite_invariant hμ hc) (t i)

/-- In particular, almost every tuple of 4N−3 positive signal levels works
simultaneously for all inputs with at most N = n+1 atoms. -/
theorem finite_design (n : ℕ) :
    ∀ᵐ t : Fin (4*n+1) → ℝ, (∀ i, 0 < t i) →
    ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.support.Finite → ν.support.Finite → μ.support.ncard ≤ n+1 → ν.support.ncard ≤ n+1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∀ i, f (t i) = g (t i)) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  exact generic_design (m:=n) (n:=n) (by omega)

/-- For a fixed finite reference, almost every sample tuple of length 2M−1
distinguishes the reference from every incongruent input with at most M=m+1 atoms. -/
theorem fixed_design (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ.support.Finite)
    {m k : ℕ} (hk : 2*m < k) :
    ∀ᵐ t : Fin k → ℝ, (∀ i, 0 < t i) →
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν.support.Finite → ν.support.ncard ≤ m+1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∀ i, f (t i) = g (t i)) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x) := by
  filter_upwards [Sampling.fixed hμ hk] with t ht
  intro hp ν _ hν hn Ω _ P _ X Z Ξ _ Q _ Y W hX hZ hx hz hind hY hW hy hw hind'
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hμ⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hν⟩
  have hf : (fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)) = mmse μ := funext fun s => (A.formula s).2
  have hg : (fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) = mmse ν := funext fun s => (B.formula s).2
  rw [hf,hg]
  constructor
  · exact ht hp ν hν hn
  exact fun hc i => congrFun (finite_invariant hμ hc) (t i)

end MMSE
