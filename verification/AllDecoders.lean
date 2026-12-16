import RConjecture
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace AllDecoders
noncomputable section
abbrev Ω := (ℝ × ℝ) × ℝ

def risks (P : Measure Ω) (W A : Ω → ℝ) : Set ℝ≥0∞ :=
  {e | ∃ g : ℝ → ℝ, Measurable g ∧ e = ∫⁻ ω, ENNReal.ofReal ((W ω - g (A ω))^2) ∂P}

lemma all_estimators {P : Measure Ω} {W A : Ω → ℝ} (hw : Measurable W)
    (ha : Measurable A) {v : ℝ} (h :
      IsLeast {r : ℝ | ∃ g : ℝ → ℝ, Measurable g ∧
          Integrable (fun ω => (W ω - g (A ω))^2) P ∧
          r = ∫ ω, (W ω - g (A ω))^2 ∂P} v) :
    IsLeast (risks P W A) (ENNReal.ofReal v) := by
  obtain ⟨⟨g,hg,hi,hv⟩,hall⟩ := h
  constructor
  · refine ⟨g,hg,?_⟩
    rw [hv]
    exact ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  · rintro _ ⟨f,hf,rfl⟩
    let D := fun ω => (W ω - f (A ω))^2
    have hm : Measurable D := (hw.sub (hf.comp ha)).pow_const 2
    have nn : 0 ≤ᵐ[P] D := Filter.Eventually.of_forall fun _ => sq_nonneg _
    change ENNReal.ofReal v ≤ ∫⁻ ω, ENNReal.ofReal (D ω) ∂P
    by_cases fin : (∫⁻ ω, ENNReal.ofReal (D ω) ∂P) = ⊤
    · rw [fin]
      exact le_top
    have hd := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable nn).mp fin
    rw [← ofReal_integral_eq_lintegral_ofReal hd nn]
    exact ENNReal.ofReal_le_ofReal (hall ⟨f,hf,hd,rfl⟩)

theorem witness :
    ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ X Y N : Ω → ℝ, Measurable X ∧ Measurable Y ∧ Measurable N ∧
      MemLp X 2 P ∧ MemLp Y 2 P ∧
      (∫ ω, X ω ∂P) = 0 ∧ (∫ ω, Y ω ∂P) = 0 ∧
      Var[X;P] = 1 ∧ Var[Y;P] = 1 ∧
      P.map N = gaussianReal 0 1 ∧ IndepFun (fun ω => (X ω,Y ω)) N P ∧
      P.map Y ≠ P.map X ∧ P.map Y ≠ P.map (fun ω => -X ω) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ v : ℝ≥0∞, 0 < v ∧ v < ⊤ ∧
        IsLeast (risks P X (fun ω => Real.sqrt s * X ω + N ω)) v ∧
        IsLeast (risks P Y (fun ω => Real.sqrt s * Y ω + N ω)) v := by
  obtain ⟨P,hP,hX,hY,hN,hn,hi,_,_,lx,ly,_,_,cx,cy,vx,vy,ne,ne',hall⟩ :=
    MMSE.Audit.common_noise_counterexample
  let X := fun ω : Ω => ω.1.1
  let Y := fun ω : Ω => ω.1.2
  let N := fun ω : Ω => ω.2
  refine ⟨P,hP,X,Y,N,hX,hY,hN,lx,ly,cx,cy,vx,vy,hn.map_eq,hi,?_,?_,?_⟩
  · exact fun eq => ne ⟨hY.aemeasurable,hX.aemeasurable,eq⟩
  · exact fun eq => ne' ⟨hY.aemeasurable,hX.neg.aemeasurable,eq⟩
  intro s hs
  obtain ⟨_,_,_,m₁,m₂,hpos,_⟩ := hall s hs
  refine ⟨_,ENNReal.ofReal_pos.mpr hpos,ENNReal.ofReal_lt_top,?_,?_⟩
  · exact all_estimators hX ((measurable_const.mul hX).add hN) m₁
  · exact all_estimators hY ((measurable_const.mul hY).add hN) m₂

#print axioms witness
end
end AllDecoders
