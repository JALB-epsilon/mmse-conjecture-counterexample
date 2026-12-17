import SourceClaim
import RConjecture

/-! # Testing the decision-theoretic formulation against the verified library -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TranslationCheck
open SourceClaim

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The infimum is attained even when all measurable estimators, including
those with infinite risk, are in the comparison. -/
theorem least_error (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    IsLeast (errors μ s) (ENNReal.ofReal (MMSE.mmse μ s)) := by
  let P := μ.prod (gaussianReal 0 1)
  have C := MMSE.canonical hi
  have hm := MMSE.Audit.decoder_minimum C s
  rw [(C.formula s).2] at hm
  obtain ⟨⟨g,hg,hint,hval⟩,hmin⟩ := hm
  constructor
  · refine ⟨g,hg,?_⟩
    rw [hval]
    exact ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun w => sq_nonneg _)
  · rintro _ ⟨f,hf,rfl⟩
    let d := fun w : ℝ × ℝ => (w.1 - f (Real.sqrt s * w.1 + w.2))^2
    have md : Measurable d := by unfold d; fun_prop
    have nd : 0 ≤ᵐ[P] d := Filter.Eventually.of_forall fun w => sq_nonneg _
    change ENNReal.ofReal (MMSE.mmse μ s) ≤ ∫⁻ w, ENNReal.ofReal (d w) ∂P
    by_cases hd : (∫⁻ w, ENNReal.ofReal (d w) ∂P) = ⊤
    · rw [hd]
      exact le_top
    have fi := (lintegral_ofReal_ne_top_iff_integrable md.aestronglyMeasurable nd).mp hd
    rw [← ofReal_integral_eq_lintegral_ofReal fi nd]
    exact ENNReal.ofReal_le_ofReal (hmin ⟨f,hf,fi,rfl⟩)

theorem optimum_eq (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    optimum μ s = ENNReal.ofReal (MMSE.mmse μ s) :=
  (least_error hi s).isGLB.sInf_eq

/-- The optimal risk is the squared conditional-expectation error for
any realization of this law with independent standard Gaussian noise. -/
theorem any_realization {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℝ}
    (hi : Integrable (fun x : ℝ => x^2) μ)
    (hX : Measurable X) (hN : Measurable N) (hx : P.map X = μ)
    (hn : P.map N = gaussianReal 0 1) (hind : IndepFun X N P) (s : ℝ) :
    Integrable (loss P X N s) P ∧
    optimum μ s = ENNReal.ofReal (∫ ω, loss P X N s ω ∂P) ∧
    (optimum μ s).toReal = ∫ ω, loss P X N s ω ∂P := by
  have C : MMSE.Channel P X N μ :=
    ⟨⟨hX.aemeasurable,hx⟩,⟨hN.aemeasurable,hn⟩,hind,hX,hN,hi⟩
  have eq : (∫ ω, loss P X N s ω ∂P) = MMSE.mmse μ s := (C.formula s).2
  refine ⟨C.loss_int s,?_,?_⟩
  · rw [eq, optimum_eq hi]
  · rw [eq, optimum_eq hi, ENNReal.toReal_ofReal (MMSE.mmse_nonneg μ s)]

/-- Two fixed, centered unit-variance laws have equal finite positive
decision risks throughout the nonnegative axis. The value at zero is one.
Every translation and either sign are excluded. -/
theorem fixed_pair :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      centered μ ∧ centered ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0) ∧
      (∀ b η : ℝ, η = 1 ∨ η = -1 → ν ≠ μ.map (fun x => b + η*x)) ∧
      optimum μ 0 = 1 ∧
      ∀ s : ℝ, 0 ≤ s → optimum μ s = optimum ν s ∧
        0 < optimum μ s ∧ optimum μ s < ⊤ ∧
        optimum μ s ∈ errors μ s ∧ optimum ν s ∈ errors ν s := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hx,hy,hxx,hyy,he,hn,hc⟩ := MMSE.Inverse.normalized_failure
  refine ⟨μ,ν,hμ,hν,⟨(MMSE.second hi).integrable (by norm_num),hx⟩,
    ⟨(MMSE.second hj).integrable (by norm_num),hy⟩,hi,hj,hxx,hyy,hc,
    fun b η hη e => hn ⟨b,η,hη,e⟩,?_,?_⟩
  · rw [optimum_eq hi, MMSE.Inverse.zero_input μ hx, hxx, ENNReal.ofReal_one]
  · intro s hs
    have C := MMSE.canonical hi
    have hp := MMSE.Audit.posterior_strictly_positive C hx hxx s
    rw [(C.formula s).2] at hp
    rw [optimum_eq hi, optimum_eq hj]
    exact ⟨congrArg ENNReal.ofReal (he s hs), ENNReal.ofReal_pos.mpr hp,
      ENNReal.ofReal_lt_top,(least_error hi s).1,(least_error hj s).1⟩

/-- Refute the implication from equal curves to agreement up to reflection. -/
theorem verdict : ¬ SourceClaim.Conjecture1 := by
  intro conjecture
  obtain ⟨μ,ν,hμ,hν,cμ,cν,_,_,_,_,_,hne,_,he⟩ := fixed_pair
  have e := (conjecture ν μ hν hμ cν cμ).mp (fun s hs => (he s hs).1.symm)
  rcases e with e | e
  · apply hne 0 1 (Or.inl rfl)
    simpa using e
  · apply hne 0 (-1) (Or.inr rfl)
    simpa using e

#print axioms any_realization
#print axioms fixed_pair
#print axioms verdict

end TranslationCheck
