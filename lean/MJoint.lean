import MShift

/-! # Law of the observation and disintegration of integrable losses -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

namespace Channel
variable (C : Channel P X Z μ)
include C

omit [IsProbabilityMeasure μ] in
lemma joint : P.map (fun ω => (X ω,Z ω)) = μ.prod noise := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map C.measurable.aemeasurable
    C.noise_measurable.aemeasurable).mp C.indep,C.input.map_eq,C.gaussian.map_eq]

lemma transform (s : ℝ) {F : ℝ × ℝ → ℝ} (hf : Measurable F)
    (hi : Integrable (fun ω => F (X ω,obs X Z s ω)) P) :
    Integrable (fun y => ∫ x, K s x y*F (x,y) ∂μ) ∧
    (∫ ω, F (X ω,obs X Z s ω) ∂P) = ∫ y, ∫ x, K s x y*F (x,y) ∂μ := by
  have hv := (C.measurable.prodMk C.noise_measurable).aemeasurable (μ:=P)
  have hj : Integrable (noisy s F) (μ.prod noise) := by
    rw [←C.joint,integrable_map_measure (noisy_meas hf _).aestronglyMeasurable hv]
    exact hi
  refine ⟨((weighting_iff hf _).mp hj).integral_prod_right,?_⟩
  rw [←weighting hf hj,←C.joint,integral_map hv (noisy_meas hf _).aestronglyMeasurable]
  rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma observation_meas (s : ℝ) : Measurable (obs X Z s) :=
  (measurable_const.mul C.measurable).add C.noise_measurable

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma square : MemLp X 2 P := by
  rw [memLp_two_iff_integrable_sq C.measurable.aestronglyMeasurable]
  have hi := C.finite
  rw [←C.input.map_eq,integrable_map_measure (by fun_prop) C.measurable.aemeasurable] at hi
  exact hi

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma loss_int (s : ℝ) :
    Integrable (fun ω => (X ω-estimator P X Z s ω)^2) P := by
  have hv : MemLp (estimator P X Z s) 2 P := C.square.condExp
  have hh := C.square.sub hv
  exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh

omit [IsProbabilityMeasure μ] in
lemma residual (s : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ ω in obs X Z s ⁻¹' A, X ω-estimator P X Z s ω ∂P = 0 := by
  have hx := C.square.integrable (by norm_num)
  have hv : Integrable (estimator P X Z s) P := integrable_condExp
  have ht := (C.observation_meas s).comap_le
  have hh : MeasurableSet[MeasurableSpace.comap (obs X Z s) inferInstance] (obs X Z s ⁻¹' A) :=
    ⟨A,hA,rfl⟩
  rw [integral_sub hx.integrableOn hv.integrableOn,estimator,setIntegral_condExp ht hx hh,sub_self]
end Channel


end MMSE
