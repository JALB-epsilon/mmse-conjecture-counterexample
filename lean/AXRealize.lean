import AXEight

/-! # Gaussian observations on probability spaces in any universe -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three.Sharp

universe u

lemma exists_channel {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ.support.Finite) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Z : Ω → ℝ), Channel P X Z μ := by
  letI : MeasurableSpace PUnit.{u+1} := ⊤
  let Ω := (ℝ × ℝ) × PUnit.{u+1}
  let P : Measure Ω := (μ.prod noise).prod (Measure.dirac PUnit.unit)
  let X : Ω → ℝ := Prod.fst ∘ Prod.fst
  let Z : Ω → ℝ := Prod.snd ∘ Prod.fst
  have hm : HasLaw Prod.fst (μ.prod noise) P := ⟨measurable_fst.aemeasurable,by simp [P]⟩
  have h := canonical (finite_second hμ)
  have hx : HasLaw X μ P := h.input.comp hm
  have hz : HasLaw Z noise P := h.gaussian.comp hm
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hZ : Measurable Z := measurable_snd.comp measurable_fst
  refine ⟨Ω,inferInstance,P,inferInstance,X,Z,hx,hz,?_,hX,hZ,finite_second hμ⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable,
    hx.map_eq,hz.map_eq]
  exact hm.map_eq

end Three.Sharp


end MMSE
