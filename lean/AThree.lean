import ACExtract

/-! # Eighth-order contact for two inequivalent three-site laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


/-- Two laws, each supported on exactly three sites, first differ at order eight. -/
theorem three_site_contact :
    ∃ (μ ν : Measure ℝ) (c : ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      ¬congruent μ ν ∧ -139 < c ∧ c < -138 ∧
      Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^8) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨p,q,c,hp,hq,hl,hu,h,hc⟩ := Three.arithmetic
  obtain ⟨A⟩ := Three.Triple.spectrum hp
  obtain ⟨B⟩ := Three.Triple.spectrum hq
  have ht := A.measured B h hc
  refine ⟨A.law,B.law,c,A.probability,B.probability,A.finite,B.finite,A.ncard,B.ncard,
    ?_,hl,hu,ht⟩
  intro he
  rw [finite_invariant A.finite he] at ht
  simp only [sub_self,zero_div] at ht
  have hz : c = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  linarith only [hu,hz]

private lemma three_site_lower_orders {μ ν : Measure ℝ} {c : ℝ} {n : ℕ}
    (h : Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^8) (𝓝[>] 0) (𝓝 c))
    (hn : n < 8) :
    Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^n) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := h.mul (h0.pow (8-n))
  rw [zero_pow (by omega : 8-n ≠ 0),mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' := (show 0 < s from hs).ne'
  rw [pow_sub₀ _ hs' hn.le]
  field_simp

/-- Every uniform accuracy order for at most three sites is at least eight. -/
theorem three_site_order_lower_bound {N : ℕ}
    (hN : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.support.Finite → ν.support.Finite → μ.support.ncard ≤ 3 → ν.support.ncard ≤ 3 →
      ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝[>] 0 →
        Tendsto (fun s : ℝ => (mmse μ s - mmse ν s)/s^N) l (𝓝 0) → congruent μ ν) :
    8 ≤ N := by
  obtain ⟨μ,ν,c,hμ,hν,hf,hg,hm,hn,he,_,_,ht⟩ := three_site_contact
  by_contra! h
  exact he (hN μ ν hf hg hm.le hn.le _ le_rfl (three_site_lower_orders ht h))

/-- The same example for any two independent standard Gaussian observation channels. -/
theorem three_site_example :
    ∃ (μ ν : Measure ℝ) (c : ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      ¬(∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x)) ∧
      -139 < c ∧ c < -138 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
    let f := fun s : ℝ => (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω)
      inferInstance] ω)^2 ∂P)
    let g := fun s : ℝ => (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω)
      inferInstance] ω)^2 ∂Q)
    Tendsto (fun s : ℝ => (f s-g s)/s^8) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨μ,ν,c,hμ,hν,hf,hg,hm,hn,he,hl,hu,ht⟩ := three_site_contact
  refine ⟨μ,ν,c,hμ,hν,hf,hg,hm,hn,he,hl,hu,?_⟩
  intro Ω _ P _ X Z Ξ _ Q _ Y W hX hZ hx hz hind hY hW hy hw hind'
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,finite_second hf⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,finite_second hg⟩
  exact ht.congr fun s => congrArg (· /s^8) (congrArg₂ (· - ·)
    (A.formula s).2.symm (B.formula s).2.symm)


end MMSE
