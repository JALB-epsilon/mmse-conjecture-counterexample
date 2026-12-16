import NBase

/-! # The probability law and moments of a finite Gaussian mixture -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Mix

variable {n : ℕ} (A : Mix n)

include A in
lemma nonempty : Nonempty (Fin n) := by
  by_contra h
  haveI : IsEmpty (Fin n) := not_nonempty_iff.mp h
  simpa using A.total

instance probability : IsProbabilityMeasure A.law := by
  constructor
  simp only [law,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (A.pos i).le),A.total,ENNReal.ofReal_one]

theorem second : Integrable (fun x : ℝ => x^2) A.law := by
  rw [law,integrable_finset_sum_measure]
  intro i _
  exact (memLp_id_gaussianReal' (μ:=A.x i) (v:=A.b i) 2
    (by norm_num)).integrable_sq.smul_measure ENNReal.ofReal_ne_top

lemma integral {f : ℝ → ℝ} (hf : Integrable f A.law) :
    (∫ x, f x ∂A.law) = ∑ i, A.w i * ∫ x, f x ∂gaussianReal (A.x i) (A.b i) := by
  rw [law,integrable_finset_sum_measure] at hf
  rw [law,integral_finset_sum_measure hf]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (A.pos i).le,smul_eq_mul]

end MMSE.SamplingLaw.Mix
