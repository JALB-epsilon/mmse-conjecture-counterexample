import RConjecture

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SourceTest
noncomputable section
abbrev Sample := (ℝ × ℝ) × ℝ

def loss (P : Measure Sample) (W N : Sample → ℝ) (r : ℝ≥0) (ω : Sample) : ℝ :=
  (W ω - MeasureTheory.condExp
    (MeasurableSpace.comap (fun z => Real.sqrt (r:ℝ) * W z + N z) (borel ℝ)) P W ω)^2

theorem guo_forward_fails :
    ¬ ∀ (P : Measure Sample) [IsProbabilityMeasure P] (X Z N : Sample → ℝ),
      Measurable X → Measurable Z → Measurable N →
      IndepFun (fun ω => (X ω,Z ω)) N P →
      P.map N = gaussianReal 0 1 →
      Integrable X P → Integrable Z P → MemLp X 2 P → MemLp Z 2 P →
      (∫ ω, X ω ∂P) = 0 → (∫ ω, Z ω ∂P) = 0 →
      Var[X; P] = 1 → Var[Z; P] = 1 →
      (∀ r : ℝ≥0, Integrable (loss P X N r) P ∧ Integrable (loss P Z N r) P ∧
        0 < (∫ ω, loss P X N r ω ∂P) ∧
        (∫ ω, loss P X N r ω ∂P) = (∫ ω, loss P Z N r ω ∂P)) →
      P.map X = P.map Z ∨ P.map X = P.map (fun ω => -Z ω) := by
  intro conjecture
  obtain ⟨P,hP,hX,hZ,hN,hn,hi,_,_,lx,lz,ix,iz,cx,cz,vx,vz,ne,ne',hall⟩ :=
    MMSE.Audit.common_noise_counterexample
  let X := fun ω : Sample => ω.1.1
  let Z := fun ω : Sample => ω.1.2
  let N := fun ω : Sample => ω.2
  have hyp := conjecture P X Z N hX hZ hN hi hn.map_eq ix iz lx lz cx cz vx vz
  have equal_or_neg : P.map X = P.map Z ∨ P.map X = P.map (fun ω => -Z ω) := by
    apply hyp
    intro r
    obtain ⟨a,b,eq,_,_,pos,_⟩ := hall r r.property
    exact ⟨a,b,pos,eq⟩
  rcases equal_or_neg with h|h
  · exact ne ⟨hZ.aemeasurable,hX.aemeasurable,h.symm⟩
  · have e : IdentDistrib X (fun ω => - Z ω) P P :=
      ⟨hX.aemeasurable,hZ.neg.aemeasurable,h⟩
    have e' := (e.comp (show Measurable (fun x : ℝ => -x) from measurable_id.neg)).symm
    apply ne'
    change IdentDistrib Z (fun ω => -X ω) P P
    simpa only [Function.comp_def,neg_neg] using e'

#print axioms guo_forward_fails
#print axioms MMSE.Audit.disproof
#print axioms MMSE.countable_counterexample
#print axioms MMSE.analytic_counterexample
#print axioms MMSE.local_counterexample
end
end SourceTest
