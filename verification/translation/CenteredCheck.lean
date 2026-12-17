import DecisionTest

/-! # Separate channel realizations and the exact residual symmetry -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TranslationCheck
open SourceClaim

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The laws work for all realizations on two arbitrary spaces. Neither an
identification nor independence between the two noise variables is required. -/
theorem separate_channels :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      centered μ ∧ centered ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ b η : ℝ, η = 1 ∨ η = -1 → ν ≠ μ.map (fun x => b + η*x)) ∧
      ∀ (Ω Ξ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ)
        (P : Measure Ω) (Q : Measure Ξ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
        (X N : Ω → ℝ) (Y W : Ξ → ℝ),
        Measurable X → Measurable N → Measurable Y → Measurable W →
        P.map X = μ → Q.map Y = ν →
        P.map N = gaussianReal 0 1 → Q.map W = gaussianReal 0 1 →
        IndepFun X N P → IndepFun Y W Q →
        ∀ s : ℝ, 0 ≤ s → Integrable (loss P X N s) P ∧ Integrable (loss Q Y W s) Q ∧
          (∫ ω, loss P X N s ω ∂P) = (∫ ξ, loss Q Y W s ξ ∂Q) ∧
          0 < (∫ ω, loss P X N s ω ∂P) ∧
          (s = 0 → (∫ ω, loss P X N s ω ∂P) = 1) := by
  obtain ⟨μ,ν,hμ,hν,cμ,cν,hi,hj,hx,hy,_,hne,h0,he⟩ := fixed_pair
  refine ⟨μ,ν,hμ,hν,cμ,cν,hi,hj,hx,hy,hne,?_⟩
  intro Ω Ξ _ _ P Q _ _ X N Y W mx mn my mw lx ly ln lw ix iy s hs
  obtain ⟨a,_,u⟩ := any_realization hi mx mn lx ln ix s
  obtain ⟨b,_,v⟩ := any_realization hj my mw ly lw iy s
  obtain ⟨eq,pos,fin,_⟩ := he s hs
  refine ⟨a,b,u.symm.trans ((congrArg ENNReal.toReal eq).trans v),?_,?_⟩
  · rw [← u]
    exact ENNReal.toReal_pos pos.ne' fin.ne
  · intro hz
    rw [← u, hz, h0, ENNReal.toReal_one]

omit [IsProbabilityMeasure ν] in
/-- For centered probability laws equality after a shift and a sign
reduces exactly to equality in law or reflection. -/
theorem centered_symmetry (cx : centered μ) (cy : centered ν) :
    (∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b + η*x)) ↔
    (ν = μ ∨ ν = μ.map (fun x => -x)) := by
  constructor
  · rintro ⟨b,η,hη,e⟩
    have hz := cy.2
    rw [e,integral_map (by fun_prop) (by fun_prop)] at hz
    change (∫ x, b + η*x ∂μ) = 0 at hz
    rw [integral_add (integrable_const b) (cx.1.const_mul η),integral_const_mul,cx.2] at hz
    have hb : b = 0 := by simpa using hz
    subst b
    rcases hη with rfl | rfl
    · exact Or.inl (by simpa using e)
    · exact Or.inr (by simpa using e)
  · rintro (e|e)
    · exact ⟨0,1,Or.inl rfl,by simpa using e⟩
    · exact ⟨0,-1,Or.inr rfl,by simpa using e⟩

/-- The same decision problem identifies a centered finite reference among
centered compactly supported laws from any infinite set of positive SNRs. -/
theorem finite_reference (hμ : μ.support.Finite) (hν : IsCompact ν.support)
    (cx : centered μ) (cy : centered ν)
    {S : Set ℝ} (hi : S.Infinite) (hp : S ⊆ Set.Ioi 0) :
    (∀ s ∈ S, optimum μ s = optimum ν s) ↔
      (ν = μ ∨ ν = μ.map (fun x => -x)) := by
  have h₁ := MMSE.finite_second hμ
  have h₂ : Integrable (fun x : ℝ => x^2) ν :=
    MMSE.SamplingLaw.CompactLaw.compact_int hν (by fun_prop)
  have h : (∀ s ∈ S, optimum μ s = optimum ν s) ↔
      (∀ s ∈ S, MMSE.mmse μ s = MMSE.mmse ν s) := by
    refine forall_congr' fun s => forall_congr' fun _ => ?_
    rw [optimum_eq h₁, optimum_eq h₂]
    exact ENNReal.ofReal_eq_ofReal_iff (MMSE.mmse_nonneg μ s) (MMSE.mmse_nonneg ν s)
  exact h.trans ((MMSE.SamplingLaw.compact_samples hμ hν hi hp).trans
    (centered_symmetry cx cy))

#print axioms separate_channels
#print axioms centered_symmetry
#print axioms finite_reference
end TranslationCheck
