import MStrip

/-! # Determination of the weighted absolute log-ratio measure -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b d δ s t r x y z h T C : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Edge

namespace Mixture
variable (P : Mixture ι) {Q : Mixture κ}

/-- Each log ratio is counted with both orientations. -/
def labels : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal (P.w i) •
    (Measure.dirac (P.r i) + Measure.dirac (-P.r i))

instance : IsFiniteMeasure P.labels := by
  constructor
  rw [labels,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.add_apply,measure_univ,smul_eq_mul,
    ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg (fun i => (P.w_pos i).le) P.summable]
  finiteness

lemma labels_transform (t : ℝ) : charFun P.labels t = 2*(P.oscillation t:ℂ) := by
  let f (x : ℝ) := Complex.exp ((t:ℂ)*x*Complex.I)
  have hi : Integrable f P.labels := by
    apply Integrable.of_bound (by unfold f;fun_prop) 1
    refine ae_of_all _ fun x => ?_
    simp only [f,←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,le_refl]
  rw [charFun_apply_real,labels,integral_sum_measure hi,oscillation,Complex.ofReal_tsum,←tsum_mul_left]
  apply tsum_congr
  intro i
  rw [integral_smul_measure,ENNReal.toReal_ofReal (P.w_pos i).le,
    integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_dirac,integral_dirac]
  erw [Complex.real_smul]
  simp only [f,Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos,Complex.ofReal_neg,
    mul_neg,show (↑(P.r i):ℂ)*t = t*P.r i by ring]
  ring

lemma labels_nonzero (i : ι) : P.labels {P.r i} ≠ 0 := by
  intro h
  rw [labels,Measure.sum_apply _ (measurableSet_singleton _),ENNReal.tsum_eq_zero] at h
  specialize h i
  rw [Measure.smul_apply,Measure.add_apply,Measure.dirac_apply_of_mem (mem_singleton _),
    smul_eq_mul] at h
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (P.w_pos i)).ne' (by simp)) h

lemma occur (hi : P.labels {x} ≠ 0) : ∃ i, |P.r i| = |x| := by
  by_contra! he
  apply hi
  rw [labels,Measure.sum_apply _ (measurableSet_singleton _),ENNReal.tsum_eq_zero]
  intro i
  have hu : P.r i ≠ x := fun h => he i (congrArg _ h)
  have hv : -P.r i ≠ x := by
    intro h
    exact he i (by rw [←h,abs_neg])
  simp [Measure.smul_apply,Measure.add_apply,hu,hv]

variable {P}

theorem labels_eq (he : P.oscillation = Q.oscillation) : P.labels = Q.labels := by
  apply Measure.ext_of_charFun
  ext t : 1
  rw [P.labels_transform,Q.labels_transform,he]

lemma match_ratio (he : P.oscillation = Q.oscillation) (i : ι) : ∃ j, |Q.r j| = |P.r i| :=
  Q.occur (by rw [←labels_eq he];exact P.labels_nonzero i)

end Mixture


end MMSE
