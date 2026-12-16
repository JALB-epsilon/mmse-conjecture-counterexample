import RDecision

/-! # Two centered inputs, the same noise, and the same attained least error -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace MMSE.Audit

/-- Both inputs and one common noise live on the same probability space.
The risks are also the attained minima over measurable estimators. -/
theorem common_noise_counterexample :
    ∃ P : Measure ((ℝ × ℝ) × ℝ), IsProbabilityMeasure P ∧
      let X := fun ω : (ℝ × ℝ) × ℝ => ω.1.1
      let Y := fun ω : (ℝ × ℝ) × ℝ => ω.1.2
      let Z := fun ω : (ℝ × ℝ) × ℝ => ω.2
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      HasLaw Z (gaussianReal 0 1) P ∧
      IndepFun (fun ω => (X ω,Y ω)) Z P ∧ IndepFun X Z P ∧ IndepFun Y Z P ∧
      MemLp X 2 P ∧ MemLp Y 2 P ∧ Integrable X P ∧ Integrable Y P ∧
      (∫ ω, X ω ∂P) = 0 ∧ (∫ ω, Y ω ∂P) = 0 ∧
      Var[X; P] = 1 ∧ Var[Y; P] = 1 ∧
      ¬ IdentDistrib Y X P P ∧ ¬ IdentDistrib Y (fun ω => -X ω) P P ∧
      ∀ s : ℝ, 0 ≤ s →
        let A := fun ω => √s * X ω + Z ω
        let B := fun ω => √s * Y ω + Z ω
        let F := fun ω => (X ω - P[X | MeasurableSpace.comap A inferInstance] ω)^2
        let G := fun ω => (Y ω - P[Y | MeasurableSpace.comap B inferInstance] ω)^2
        Integrable F P ∧ Integrable G P ∧ (∫ ω, F ω ∂P) = (∫ ω, G ω ∂P) ∧
        IsLeast {r : ℝ | ∃ g : ℝ → ℝ, Measurable g ∧
          Integrable (fun ω => (X ω - g (A ω))^2) P ∧
          r = ∫ ω, (X ω - g (A ω))^2 ∂P} (∫ ω, F ω ∂P) ∧
        IsLeast {r : ℝ | ∃ g : ℝ → ℝ, Measurable g ∧
          Integrable (fun ω => (Y ω - g (B ω))^2) P ∧
          r = ∫ ω, (Y ω - g (B ω))^2 ∂P} (∫ ω, F ω ∂P) ∧
        0 < (∫ ω, F ω ∂P) ∧ (∫ ω, F ω ∂P) ≤ 1/(1+s) ∧
        (s = 0 → (∫ ω, F ω ∂P) = 1) := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hx,hy,hv,hw,he,hn,_⟩ := Inverse.normalized_failure
  let P := (μ.prod ν).prod (gaussianReal 0 1)
  let X := fun ω : (ℝ × ℝ) × ℝ => ω.1.1
  let Y := fun ω : (ℝ × ℝ) × ℝ => ω.1.2
  let Z := fun ω : (ℝ × ℝ) × ℝ => ω.2
  have hpair : HasLaw Prod.fst (μ.prod ν) P := ⟨measurable_fst.aemeasurable,by simp [P]⟩
  have hZ : HasLaw Z (gaussianReal 0 1) P :=
    ⟨measurable_snd.aemeasurable,by simp [P,Z]⟩
  have hX : HasLaw X μ P :=
    (show HasLaw Prod.fst μ (μ.prod ν) from ⟨measurable_fst.aemeasurable,by simp⟩).comp hpair
  have hY : HasLaw Y ν P :=
    (show HasLaw Prod.snd ν (μ.prod ν) from ⟨measurable_snd.aemeasurable,by simp⟩).comp hpair
  have hZ' : IndepFun Prod.fst Z P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable,show (fun ω : (ℝ × ℝ) × ℝ => (ω.1,Z ω)) = id by rfl]
    simp [P]
  have cx : Channel P X Z μ :=
    ⟨hX,hZ,hZ'.comp measurable_fst measurable_id,by fun_prop,measurable_snd,hi⟩
  have cy : Channel P Y Z ν :=
    ⟨hY,hZ,hZ'.comp measurable_snd measurable_id,by fun_prop,measurable_snd,hj⟩
  refine ⟨P,inferInstance,cx.measurable,cy.measurable,measurable_snd,hZ,hZ',
    cx.indep,cy.indep,cx.square,cy.square,cx.square.integrable (by norm_num),
    cy.square.integrable (by norm_num),hX.integral_eq.trans hx,hY.integral_eq.trans hy,
    unit_variance cx hx hv,unit_variance cy hy hw,?_,?_,?_⟩
  · intro h
    apply hn
    have hc : ν = μ := hY.map_eq.symm.trans (h.map_eq.trans hX.map_eq)
    exact ⟨0,1,Or.inl rfl,by simpa using hc⟩
  · intro h
    apply hn
    refine ⟨0,-1,Or.inr rfl,?_⟩
    rw [← hX.map_eq,Measure.map_map (by fun_prop) cx.measurable]
    simpa [Function.comp_def] using hY.map_eq.symm.trans h.map_eq
  · intro s hs
    have h := (cx.formula s).2.trans ((he s hs).trans (cy.formula s).2.symm)
    have hh := decoder_minimum cy s
    rw [← h] at hh
    refine ⟨cx.loss_int s,cy.loss_int s,h,decoder_minimum cx s,hh,
      posterior_strictly_positive cx hx hv s,posterior_upper cx hx hv hs,?_⟩
    intro hz
    exact (cx.formula s).2.trans (by rw [hz,Inverse.zero_input μ hx,hv])

end MMSE.Audit
