import MSamples

/-! # Identifying laws by transport of the atom masses -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def congruent (μ ν : Measure ℝ) : Prop :=
  ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x)

lemma Spaced.on_set (H : Spaced μ d) (hd : 0 < d) (hs : MeasurableSet S) :
    HasSum (S.indicator (mass μ)) (μ.real S) := by
  have hi : Integrable (S.indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (μ:=μ) (1:ℝ)).indicator hs
  rw [←integral_indicator_one hs]
  convert H.integrate hd hi using 1
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

lemma transport (hd : 0 < d) (H : Spaced μ d) (J : Spaced ν d)
    (hf : Measurable f) (hi : Function.Injective f)
    (he : ∀ x ∈ μ.support, mass μ x = mass ν (f x)) : ν = μ.map f := by
  haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  symm
  apply Measure.eq_of_le_of_isProbabilityMeasure
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply hf hs,←ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  change μ.real (f ⁻¹' s) ≤ ν.real s
  rw [←(H.on_set hd (hf hs)).tsum_eq,←(J.on_set hd hs).tsum_eq]
  apply (H.on_set hd (hf hs)).summable.tsum_le_tsum_of_inj f hi _ _ (J.on_set hd hs).summable
  · intro c _
    by_cases hc : c ∈ s
    · rw [indicator_of_mem hc]; exact mass_nonneg _ _
    rw [indicator_of_notMem hc]
  intro x
  by_cases hx : f x ∈ s
  · rw [indicator_of_mem (mem_preimage.mpr hx),indicator_of_mem hx]
    by_cases hv : x ∈ μ.support
    · exact (he x hv).le
    rw [mass_off hv]
    exact mass_nonneg _ _
  rw [indicator_of_notMem hx,indicator_of_notMem (mt mem_preimage.mp hx)]

lemma translate (hd : 0 < d) (H : Spaced μ d) (J : Spaced ν d) (b : ℝ)
    (he : ∀ x ∈ μ.support, mass μ x = mass ν (b+x)) : congruent μ ν := by
  refine ⟨b,1,Or.inl rfl,?_⟩
  simpa only [one_mul] using
    transport hd H J (f:=fun x => b+x) (by fun_prop) (fun _ _ h => add_left_cancel h) he

lemma reflect (hd : 0 < d) (H : Spaced μ d) (J : Spaced ν d) (b : ℝ)
    (he : ∀ x ∈ μ.support, mass μ x = mass ν (b-x)) : congruent μ ν := by
  refine ⟨b,-1,Or.inr rfl,?_⟩
  simpa only [neg_one_mul,sub_eq_add_neg] using
    transport hd H J (f:=fun x => b-x) (by fun_prop) (fun x y h => by linarith) he


end MMSE
