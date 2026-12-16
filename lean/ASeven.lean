import ADConstruct

/-! # Distinct three-site laws at arbitrary prescribed signal levels -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


/-- Any seven prescribed positive signal levels have two incongruent three-site
priors with identical MMSE samples. Their supports can be placed in any
neighborhood of zero. -/
theorem three_site_samples {k : ℕ} (hk : k ≤ 7) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      μ.support ⊆ U ∧ ν.support ⊆ U ∧ ¬congruent μ ν ∧
      ∀ i, mmse μ (t i) = mmse ν (t i) :=
  Three.Design.samples hk ht hU

/-- A universal sampling design for three sites requires at least eight samples. -/
theorem three_site_sample_lower_bound {k : ℕ} {t : Fin k → ℝ} (ht : ∀ i, 0 < t i)
    (h : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.support.Finite → ν.support.Finite → μ.support.ncard = 3 → ν.support.ncard = 3 →
      (∀ i, mmse μ (t i) = mmse ν (t i)) → congruent μ ν) :
    8 ≤ k := by
  by_contra! hk
  obtain ⟨μ,ν,hμ,hν,hf,hg,hn,hm,_,_,he,hs⟩ :=
    three_site_samples (Nat.le_of_lt_succ hk) ht univ_mem
  exact he (h μ ν hf hg hn hm hs)

/-- The sampling ambiguity stated in terms of conditional expectations for
arbitrary independent standard Gaussian observations. -/
theorem three_site_sample_example {k : ℕ} (hk : k ≤ 7) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      μ.support ⊆ U ∧ ν.support ⊆ U ∧
      ¬(∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω)
      inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω)
      inferInstance] ω)^2 ∂Q)
    ∀ i, f (t i) = g (t i) := by
  obtain ⟨μ,ν,hμ,hν,hf,hg,hn,hm,ha,hb,he,hs⟩ := three_site_samples hk ht hU
  refine ⟨μ,ν,hμ,hν,hf,hg,hn,hm,ha,hb,he,?_⟩
  intro Ω _ P _ X Z Ξ _ Q _ Y W hX hZ hx hz hind hY hW hy hw hind' _ _ i
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hf⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hg⟩
  exact (A.formula _).2.trans ((hs i).trans (B.formula _).2.symm)

end MMSE
