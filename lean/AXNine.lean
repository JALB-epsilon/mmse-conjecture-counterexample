import AXRealize

/-! # Sharp generic sampling threshold for three-site Gaussian channels -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


/-- The open ambiguity for eight samples, in terms of conditional expectations
for independently noised observations on arbitrary probability spaces. -/
theorem three_site_bad_eight_example {U : Set ℝ} (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ V : Set (Fin 8 → ℝ), IsOpen V ∧ V.Nonempty ∧
      ∀ t ∈ V, (∀ i, 0 < t i) ∧ StrictMono t ∧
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
  obtain ⟨V,ho,hv,hV⟩ := three_site_bad_eight_open hU
  refine ⟨V,ho,hv,fun t ht => ?_⟩
  obtain ⟨hp,hm',μ,ν,hμ,hν,hf,hg,hn,hm,ha,hb,he,hs⟩ := hV t ht
  refine ⟨hp,hm',μ,ν,hμ,hν,hf,hg,hn,hm,ha,hb,he,?_⟩
  intro Ω _ P _ X Z Ξ _ Q _ Y W hX hZ hx hz hind hY hW hy hw hind' _ _ i
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hf⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hg⟩
  exact (A.formula _).2.trans ((hs i).trans (B.formula _).2.symm)

universe u v

/-- Almost every positive tuple identifies all priors with at most three sites
up to translation and reflection exactly when its length is at least nine. -/
theorem three_site_generic_channel (k : ℕ) :
    (∀ᵐ t : Fin k → ℝ, (∀ i, 0 < t i) →
    ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.support.Finite → ν.support.Finite → μ.support.ncard ≤ 3 → ν.support.ncard ≤ 3 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type v} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)
    (∀ i, f (t i) = g (t i)) ↔ ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x)) ↔ 9 ≤ k := by
  constructor
  · intro h
    refine (three_site_generic_threshold k).mp ?_
    filter_upwards [h] with t ht
    intro hp μ ν _ _ hf hg hn hm he
    obtain ⟨Ω,m,P,hP,X,Z,A⟩ := Three.Sharp.exists_channel.{u} hf
    obtain ⟨Ξ,n,Q,hQ,Y,W,B⟩ := Three.Sharp.exists_channel.{v} hg
    apply (ht hp μ ν hf hg hn hm A.measurable A.noise_measurable A.input A.gaussian A.indep
      B.measurable B.noise_measurable B.input B.gaussian B.indep).mp
    intro i
    exact (A.formula _).2.trans ((he i).trans (B.formula _).2.symm)
  exact fun hk => generic_design (n:=2) (m:=2) (by omega)


end MMSE
