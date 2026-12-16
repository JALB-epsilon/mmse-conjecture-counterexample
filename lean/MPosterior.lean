import MJoint
import MKernel

/-! # Identification of the actual conditional mean and the MMSE integral -/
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

lemma decoder (s : ℝ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ estimator P X Z s = f ∘ obs X Z s ∧
      (∀ᵐ y, f y = average μ s y) := by
  have hd : StronglyMeasurable[MeasurableSpace.comap (obs X Z s) inferInstance]
      (estimator P X Z s) := stronglyMeasurable_condExp
  obtain ⟨f,hf,he⟩ := hd.exists_eq_measurable_comp
  refine ⟨f,hf.measurable,he,?_⟩
  let F : ℝ × ℝ → ℝ := fun z => z.1-f z.2
  have hm : Measurable F := measurable_fst.sub (hf.measurable.comp measurable_snd)
  have hi : Integrable (fun ω => F (X ω,obs X Z s ω)) P := by
    have hx := C.square.integrable (by norm_num)
    have hv : Integrable (estimator P X Z s) P := integrable_condExp
    rw [he] at hv
    exact hx.sub hv
  let R := fun y => ∫ x, K s x y*(x-f y) ∂μ
  have hj : Integrable R := (C.transform s hm hi).1
  suffices hh : R =ᵐ[volume] 0 from hh.mono fun y hy =>
    (posterior C.finite s y (f y)).mp hy
  apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hj.integrableOn)
  intro A hA _
  let D : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  have hD : MeasurableSet D := measurable_snd hA
  have hx : (fun ω => (D.indicator F) (X ω,obs X Z s ω)) =
      (obs X Z s ⁻¹' A).indicator (fun ω => X ω-estimator P X Z s ω) := by
    ext ω
    by_cases h : obs X Z s ω ∈ A
    · rw [indicator_of_mem (show (X ω,obs X Z s ω) ∈ D from h),
        indicator_of_mem (show ω ∈ obs X Z s ⁻¹' A from h),he]
      rfl
    rw [indicator_of_notMem (show (X ω,obs X Z s ω) ∉ D from h),
        indicator_of_notMem (show ω ∉ obs X Z s ⁻¹' A from h)]
  have hu : Integrable (fun ω => D.indicator F (X ω,obs X Z s ω)) P := by
    rw [hx,he]
    exact hi.indicator (C.observation_meas s hA)
  have hv := (C.transform s (hm.indicator hD) hu).2
  have hy : (fun y => ∫ x, K s x y*D.indicator F (x,y) ∂μ) = A.indicator R := by
    ext y
    by_cases h : y ∈ A <;> simp [indicator,D,h,R,F]
  change ∫ ω, (D.indicator F) (X ω,obs X Z s ω) ∂P = _ at hv
  rw [←integral_indicator hA,←hy]
  exact hv.symm.trans ((integral_congr_ae (Eventually.of_forall (congrFun hx))).trans
    ((integral_indicator (C.observation_meas s hA)).trans (C.residual s hA)))

lemma formula (s : ℝ) : Integrable (risk μ s) ∧ curve P X Z s = mmse μ s := by
  obtain ⟨f,hf,he,ha⟩ := C.decoder s
  have hi := C.loss_int s
  rw [he] at hi
  let F : ℝ × ℝ → ℝ := fun z => (z.1-f z.2)^2
  have hm : Measurable F := (measurable_fst.sub (hf.comp measurable_snd)).pow_const 2
  obtain ⟨hj,hv⟩ := C.transform s hm hi
  have hg : (fun y => ∫ x, K s x y*F (x,y) ∂μ) =ᵐ[volume] risk μ s := by
    filter_upwards [ha] with y hy
    dsimp only [F]
    rw [hy]
    rfl
  rw [curve,he]
  exact ⟨hj.congr hg,hv.trans (integral_congr_ae hg)⟩

end Channel


end MMSE
