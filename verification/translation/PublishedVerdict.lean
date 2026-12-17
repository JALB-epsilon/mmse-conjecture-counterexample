import PublishedQuestion
import UCounterexample

/-! # Use only the countable witness theorem to refute the published implication -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TranslationCheck

/-- The sole MMSE result invoked here is the countable witness theorem.
The two integrals are finite by explicit hypotheses of that theorem. -/
theorem published_conjecture_false : ¬ PublishedQuestion.ConjectureOne := by
  intro claim
  obtain ⟨μ,ν,hμ,hν,hi,hj,hx,hy,_,_,hn,_,lX,lY,lN,lW,ix,iy,all⟩ :=
    MMSE.countable_counterexample
  have ux : MemLp (fun x : ℝ => x) 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi
  have uy : MemLp (fun x : ℝ => x) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hj
  let γ := gaussianReal 0 1
  let P := μ.prod γ
  let Q := ν.prod γ
  let A := fun w : ℝ × ℝ => w.1
  let B := fun w : ℝ × ℝ => w.2
  have mx : Integrable A P := (ux.integrable (by norm_num)).comp_fst γ
  have my : Integrable A Q := (uy.integrable (by norm_num)).comp_fst γ
  have eq : ∀ s : ℝ, 0 ≤ s →
      PublishedQuestion.M Q A B s = PublishedQuestion.M P A B s := by
    intro s hs
    obtain ⟨i,j,e⟩ := all s hs
    have u := ofReal_integral_eq_lintegral_ofReal i
      (Filter.Eventually.of_forall fun w => sq_nonneg _)
    have v := ofReal_integral_eq_lintegral_ofReal j
      (Filter.Eventually.of_forall fun w => sq_nonneg _)
    exact v.symm.trans ((congrArg ENNReal.ofReal e.symm).trans u)
  have h := (claim (ℝ × ℝ) (ℝ × ℝ) inferInstance inferInstance Q P
    inferInstance inferInstance A B A B measurable_fst measurable_snd
    measurable_fst measurable_snd my mx (lY.integral_eq.trans hy)
    (lX.integral_eq.trans hx) lW.map_eq lN.map_eq iy ix).mp eq
  rcases h with h | h
  · apply hn 0 1 (Or.inl rfl)
    have e : ν = μ := lY.map_eq.symm.trans (h.trans lX.map_eq)
    simpa using e
  · apply hn 0 (-1) (Or.inr rfl)
    have e : ν = μ.map (fun x => -x) := by
      rw [← lX.map_eq, Measure.map_map (by fun_prop) measurable_fst]
      exact lY.map_eq.symm.trans h
    simpa using e

#print axioms published_conjecture_false
end TranslationCheck
