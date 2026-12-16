import MExtremal

/-! # Failure at the boundary exponent -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d a b h t u : ℝ} {n m i j k : ℕ}
variable {T C δ r : ℝ}

lemma pos_input (hi : Integrable (fun x : ℝ => x^2) μ)
    (hx : x ∈ μ.support) (hz : z ∈ μ.support) (hne : x ≠ z) (s : ℝ) : 0 < mmse μ s := by
  have hp (y : ℝ) : 0 < risk μ s y := by
    let v := average μ s y
    have ht : ∃ u ∈ μ.support, u ≠ v := by
      by_cases h : x = v
      · exact ⟨z,hz,h ▸ hne.symm⟩
      exact ⟨x,hx,h⟩
    obtain ⟨u,hu,hv⟩ := ht
    rw [risk,cost,integral_pos_iff_support_of_nonneg
      (fun w => mul_nonneg (K_pos s w y).le (sq_nonneg _)) (cost_int hi _ _ _)]
    apply (Measure.mem_support_iff_forall u).mp hu
    apply mem_of_superset (isOpen_ne_fun continuous_id (continuous_const (y:=v)) |>.mem_nhds hv)
    intro w hw
    exact (mul_pos (K_pos s w y) (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))).ne'
  rw [mmse,integral_pos_iff_support_of_nonneg (risk_nonneg μ s) (risk_int hi s)]
  rw [show Function.support (risk μ s) = univ from eq_univ_of_forall (fun y => (hp y).ne')]
  exact isOpen_univ.measure_pos (μ:=volume) univ_nonempty

omit [IsProbabilityMeasure μ] in
lemma nonconstant (hx : x ∈ μ.support) (hz : z ∈ μ.support) (hne : x ≠ z) :
    ¬congruent μ (Measure.dirac 0) := by
  rintro ⟨c,η,hη,he⟩
  let f := fun t : ℝ => c+η*t
  have hm : Continuous f := by unfold f;fun_prop
  have hu (w) (hw : w ∈ μ.support) : f w = 0 := by
    by_contra h
    have hh := (Measure.mem_support_iff_forall w).mp hw _
      (hm.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds h))
    have hb : Measure.dirac (0:ℝ) ({0}ᶜ) = 0 := by simp
    rw [he,Measure.map_apply hm.measurable (measurableSet_singleton _).compl] at hb
    exact hh.ne' hb
  exact hne (motion_injective c hη ((hu x hx).trans (hu z hz).symm))
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

variable (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
    (hi : Integrable (fun x : ℝ => x^2) μ)
include hX hZ hx hz hind hi

/-- A deterministic competitor has zero risk. It satisfies the boundary
estimate and the reverse inequality for any nonconstant separated reference. -/
theorem boundary_failure (hd : 0 < d)
    (H : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y → d ≤ y-x)
    (hu : x ∈ μ.support) (hv : z ∈ μ.support) (hne : x ≠ z) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → 0 < (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) ∧
      (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) ≤ C*Real.exp (-s*(d^2/8))) ∧
    (∀ s : ℝ, (∫ ω, ((0:ℝ)-P[(0 : Ω → ℝ) | MeasurableSpace.comap
      (fun ω => √s*0 + Z ω) inferInstance] ω)^2 ∂P) = 0) ∧
    ¬∃ c η : ℝ, (η = 1 ∨ η = -1) ∧
      Measure.dirac (0:ℝ) = μ.map (fun x => c+η*x) := by
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  refine ⟨⟨|tailMass d|,abs_nonneg _,fun s hs => ?_⟩,fun s => ?_,nonconstant hu hv hne⟩
  · exact ⟨(pos_input hi hu hv hne s).trans_eq (A.formula s).2.symm,
      (A.formula s).2.trans_le ((Spaced.upper H hi hd hs).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))⟩
  simp


end MMSE
