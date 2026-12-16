import NDLower
import NDUpper

/-! # High signal MMSE dimension of a finite Gaussian mixture -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Mix

variable {n : ℕ} (A : Mix n)

/-- The mass outside any finite set containing all the atoms is the sum of the
weights of the positive-variance components. -/
lemma diffuse_mass (S : Finset ℝ) (hS : ∀ i, A.b i = 0 → A.x i ∈ S) :
    A.law.real (S : Set ℝ)ᶜ = ∑ i, if A.b i = 0 then 0 else A.w i := by
  rw [measureReal_def,law,Measure.finset_sum_apply,
    ENNReal.toReal_sum (fun _ _ => by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (A.pos i).le]
  by_cases hb : A.b i = 0
  · simp [hb,gaussianReal_zero_var,hS i hb]
  haveI := noAtoms_gaussianReal (μ:=A.x i) hb
  rw [if_neg hb,measure_compl S.measurableSet (measure_ne_top _ _),
    S.finite_toSet.measure_zero _,measure_univ,tsub_zero,ENNReal.toReal_one,mul_one]

/-- The high signal limit of the scaled MMSE is the total weight of the
positive-variance components, allowing coincident sites and variances. -/
theorem dimension :
    Tendsto (fun s => s * mmse A.law s) atTop
      (𝓝 (∑ i, if A.b i = 0 then 0 else A.w i)) := by
  refine tendsto_order.mpr ⟨A.dimension_lower,fun r hr => ?_⟩
  apply dimension_upper A.second (Finset.univ.image A.x)
  rw [A.diffuse_mass _ (fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)]
  exact hr

end MMSE.SamplingLaw.Mix
