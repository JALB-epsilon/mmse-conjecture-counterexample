import DensityMinimum
import UNormalized

/-!
Connect the construction to the Mathlib-only minimum. The explicit integrals
agree by unfolding definitions. There is no application of a library
conditional-expectation or estimator theorem in this step.
-/
open MeasureTheory Set
open scoped ENNReal
namespace DensityAudit

theorem verified : witness := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hx,hy,hxx,hyy,he,hn,hc⟩ :=
    MMSE.Inverse.normalized_failure
  refine ⟨μ,ν,hμ,hν,(square hi).integrable (by norm_num),
    (square hj).integrable (by norm_num),hi,hj,hx,hy,hxx,hyy,hc,?_,?_⟩
  · intro b e hes
    by_contra! h
    apply hn
    refine ⟨b,e,hes,Measure.ext_of_Iic _ _ ?_⟩
    intro c
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    exact h c
  · intro s hs
    have eq : optimum μ s = optimum ν s := he s hs
    obtain ⟨pos,bound,zero,hmin⟩ := least hi hx hxx s
    refine ⟨ENNReal.ofReal (optimum μ s),pos,bound,zero,hmin,?_⟩
    rw [eq]
    exact (least hj hy hyy s).2.2.2

#print attainable
#print witness
#print axioms verified
end DensityAudit
