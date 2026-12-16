import UCounterexample

/-! An independent restatement. Three random variables X, Y, Z on one probability space, written with
Mathlib notions only, give the exact negation of Conjecture 1 of Guo, Wu, Shamai and Verdú for centered
inputs of finite variance. Run `lake env lean verification/Restatement.lean` after building. -/
open MeasureTheory ProbabilityTheory MMSE MMSE.Inverse

theorem mmse_conjecture_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X Y Z : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      Integrable (fun ω => X ω ^ 2) P ∧ Integrable (fun ω => Y ω ^ 2) P ∧
      ∫ ω, X ω ∂P = 0 ∧ ∫ ω, Y ω ∂P = 0 ∧
      P.map Z = gaussianReal 0 1 ∧ IndepFun X Z P ∧ IndepFun Y Z P ∧
      (∀ s : ℝ, 0 ≤ s →
        ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω => √s * X ω + Z ω) inferInstance] ω) ^ 2 ∂P =
        ∫ ω, (Y ω - P[Y | MeasurableSpace.comap (fun ω => √s * Y ω + Z ω) inferInstance] ω) ^ 2 ∂P) ∧
      P.map Y ≠ P.map X ∧ P.map Y ≠ P.map (fun ω => -X ω) := by
  obtain ⟨μ, ν, hμ, hν, jμ, jν, mμ, mν, hm, hne, -⟩ := centered_failure
  let P : Measure ((ℝ × ℝ) × ℝ) := (μ.prod ν).prod (gaussianReal 0 1)
  have lX : MeasurePreserving (fun ω : (ℝ × ℝ) × ℝ => ω.1.1) P μ :=
    measurePreserving_fst.comp measurePreserving_fst
  have lY : MeasurePreserving (fun ω : (ℝ × ℝ) × ℝ => ω.1.2) P ν :=
    measurePreserving_snd.comp measurePreserving_fst
  have lZ : MeasurePreserving (fun ω : (ℝ × ℝ) × ℝ => ω.2) P (gaussianReal 0 1) := measurePreserving_snd
  have dX : IndepFun (fun ω : (ℝ × ℝ) × ℝ => ω.1.1) (fun ω => ω.2) P :=
    indepFun_prod (X := Prod.fst) (Y := id) measurable_fst measurable_id
  have dY : IndepFun (fun ω : (ℝ × ℝ) × ℝ => ω.1.2) (fun ω => ω.2) P :=
    indepFun_prod (X := Prod.snd) (Y := id) measurable_snd measurable_id
  have cX : Channel P (fun ω => ω.1.1) (fun ω => ω.2) μ :=
    ⟨⟨lX.measurable.aemeasurable, lX.map_eq⟩, ⟨lZ.measurable.aemeasurable, lZ.map_eq⟩, dX,
      lX.measurable, lZ.measurable, jμ⟩
  have cY : Channel P (fun ω => ω.1.2) (fun ω => ω.2) ν :=
    ⟨⟨lY.measurable.aemeasurable, lY.map_eq⟩, ⟨lZ.measurable.aemeasurable, lZ.map_eq⟩, dY,
      lY.measurable, lZ.measurable, jν⟩
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, P, inferInstance, fun ω => ω.1.1, fun ω => ω.1.2, fun ω => ω.2,
    lX.measurable, lY.measurable, lZ.measurable, ?_, ?_, ?_, ?_, lZ.map_eq, dX, dY, ?_, ?_, ?_⟩
  · exact (lX.integrable_comp jμ.aestronglyMeasurable).mpr jμ
  · exact (lY.integrable_comp jν.aestronglyMeasurable).mpr jν
  · have h := integral_map (μ := P) lX.measurable.aemeasurable (f := fun x : ℝ => x)
      aestronglyMeasurable_id
    rw [lX.map_eq] at h
    exact h.symm.trans mμ
  · have h := integral_map (μ := P) lY.measurable.aemeasurable (f := fun x : ℝ => x)
      aestronglyMeasurable_id
    rw [lY.map_eq] at h
    exact h.symm.trans mν
  · intro s hs
    have h : mmse μ s = mmse ν s := hm s hs
    exact (cX.formula s).2.trans (h.trans (cY.formula s).2.symm)
  · intro h
    rw [lX.map_eq, lY.map_eq] at h
    exact hne ⟨0, 1, Or.inl rfl, by simpa using h⟩
  · intro h
    have e : P.map (fun ω : (ℝ × ℝ) × ℝ => -ω.1.1) = μ.map (fun x => -x) := by
      rw [← lX.map_eq, Measure.map_map (by fun_prop) lX.measurable]; rfl
    rw [lY.map_eq, e] at h
    exact hne ⟨0, -1, Or.inr rfl, by simpa using h⟩

#print axioms mmse_conjecture_false
