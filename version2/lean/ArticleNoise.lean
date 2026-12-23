import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Tools for Remark 3.5: independent extra noise, and isometries that map a line to itself -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Article

/-- An observation that is independent of the input and of the first observation is useless. -/
theorem condExp_extra {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {W : Ω → β} (hX : Measurable X) (hi : Integrable X P)
    (hY : Measurable Y) (hW : Measurable W) (ind : IndepFun (fun ω => (X ω, Y ω)) W P) :
    P[X | MeasurableSpace.comap (fun ω => (Y ω, W ω)) inferInstance] =ᵐ[P]
      P[X | MeasurableSpace.comap Y inferInstance] := by
  have hYW : Measurable fun ω => (Y ω, W ω) := hY.prodMk hW
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have le₁ : MeasurableSpace.comap Y inferInstance ≤
      MeasurableSpace.comap (fun ω => (Y ω, W ω)) inferInstance := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩
  have le₂ : MeasurableSpace.comap Y inferInstance ≤
      MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨Prod.snd ⁻¹' A, measurable_snd hA, rfl⟩
  have le₃ : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩
  set g := P[X | MeasurableSpace.comap Y inferInstance] with hg
  have gi : Integrable g P := integrable_condExp
  have gm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] g := stronglyMeasurable_condExp
  let h : Ω → ℝ := fun ω => g ω - X ω
  have hh : Integrable h P := gi.sub hi
  have hm : StronglyMeasurable[MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance] h :=
    (gm.mono le₂).sub ((comap_measurable X).stronglyMeasurable.mono le₃)
  have zero (A : Set ℝ) (hA : MeasurableSet A) : ∫ ω in Y ⁻¹' A, h ω ∂P = 0 := by
    rw [integral_sub gi.integrableOn hi.integrableOn, hg,
      setIntegral_condExp hY.comap_le hi ⟨A, hA, rfl⟩, sub_self]
  have rect (A : Set ℝ) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫ ω in Y ⁻¹' A ∩ W ⁻¹' B, h ω ∂P = 0 := by
    have hs : MeasurableSet[MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance] (Y ⁻¹' A) :=
      le₂ _ ⟨A, hA, rfl⟩
    have hc := condExp_indep_eq hXY.comap_le hW.comap_le (hm.indicator hs) ind
    have h1 : Integrable ((Y ⁻¹' A).indicator h) P := hh.indicator (hY hA)
    rw [inter_comm, ← setIntegral_indicator (hY hA),
      ← setIntegral_condExp hW.comap_le h1 ⟨B, hB, rfl⟩,
      setIntegral_congr_ae (hW hB) (hc.mono fun ω hω _ => hω), integral_indicator (hY hA), zero A hA]
    simp
  have all (T : Set (ℝ × β)) (hT : MeasurableSet T) :
      ∫ ω in (fun ω => (Y ω, W ω)) ⁻¹' T, h ω ∂P = 0 := by
    induction T, hT using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic T hT =>
      obtain ⟨A, hA, B, hB, rfl⟩ := hT
      exact rect A B hA hB
    | compl T hT ih =>
      have h2 := integral_add_compl (hYW hT) hh
      have h3 : ∫ ω, h ω ∂P = 0 := by simpa using zero univ MeasurableSet.univ
      rw [ih, zero_add, h3] at h2
      exact h2
    | iUnion F hd hF ih =>
      rw [preimage_iUnion, integral_iUnion (fun i => hYW (hF i))
        (fun i j hij => (hd hij).preimage _) hh.integrableOn]
      simp [ih]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hYW.comap_le hi (fun _ _ _ => gi.integrableOn) ?_
    (gm.mono le₁).aestronglyMeasurable).symm
  rintro _ ⟨T, hT, rfl⟩ -
  have h4 := all T hT
  rwa [integral_sub gi.integrableOn hi.integrableOn, sub_eq_zero] at h4

/-- A distance preserving function on a set of real numbers is a translation or a reflection. -/
lemma line_rigid {A : Set ℝ} {g : ℝ → ℝ} (hg : ∀ x ∈ A, ∀ y ∈ A, |g x - g y| = |x - y|) :
    ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ x ∈ A, g x = b + η * x := by
  by_cases h : ∃ p ∈ A, ∃ q ∈ A, p ≠ q
  · obtain ⟨p, hp, q, hq, hpq⟩ := h
    have hs : p - q ≠ 0 := sub_ne_zero.mpr hpq
    rcases abs_eq_abs.mp (hg p hp q hq) with h1 | h1
    · refine ⟨g p - p, 1, Or.inl rfl, fun x hx => ?_⟩
      rcases abs_eq_abs.mp (hg x hx p hp) with h2 | h2
      · linarith
      rcases abs_eq_abs.mp (hg x hx q hq) with h3 | h3
      · linarith
      exact absurd (by linarith) hs
    · refine ⟨g p + p, -1, Or.inr rfl, fun x hx => ?_⟩
      rcases abs_eq_abs.mp (hg x hx p hp) with h2 | h2
      · rcases abs_eq_abs.mp (hg x hx q hq) with h3 | h3
        · exact absurd (by linarith) hs
        · linarith
      · linarith
  · push Not at h
    by_cases hA : A.Nonempty
    · obtain ⟨p, hp⟩ := hA
      refine ⟨g p - p, 1, Or.inl rfl, fun x hx => ?_⟩
      rw [h x hx p hp]
      ring
    · exact ⟨0, 1, Or.inl rfl, fun x hx => absurd ⟨x, hx⟩ hA⟩

/-- If an isometry maps the image of `μ` on a line to the image of `ν` on the same line, then `ν` is
the image of `μ` under a translation or a reflection. -/
theorem congruent_of_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {e : E} (he : ‖e‖ = 1) {T : E → E} (hT : Isometry T)
    {μ ν : Measure ℝ} (h : (μ.map fun x : ℝ => x • e).map T = ν.map fun x : ℝ => x • e) :
    ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map fun x => b + η * x := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have mi : Measurable fun x : ℝ => x • e := (by fun_prop : Continuous fun x : ℝ => x • e).measurable
  have mp : Measurable fun v : E => ⟪e, v⟫ := (by fun_prop : Continuous fun v : E => ⟪e, v⟫).measurable
  have mT := hT.continuous.measurable
  let D : Set E := {v | ⟪e, v⟫ • e = v}
  have hD : MeasurableSet D := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  let g : ℝ → ℝ := fun x => ⟪e, T (x • e)⟫
  let A : Set ℝ := {x | T (x • e) ∈ D}
  have hA : ∀ᵐ x ∂μ, x ∈ A := by
    have h1 : ∀ᵐ v ∂(ν.map fun x : ℝ => x • e), v ∈ D := by
      refine (ae_map_iff mi.aemeasurable hD).mpr (ae_of_all _ fun x => ?_)
      change ⟪e, x • e⟫ • e = x • e
      rw [inner_smul_right, hee, mul_one]
    rw [← h] at h1
    exact (ae_map_iff mi.aemeasurable (mT hD)).mp ((ae_map_iff mT.aemeasurable hD).mp h1)
  obtain ⟨b, η, hη, hg⟩ := line_rigid (A := A) (g := g) (by
    intro x hx y hy
    have h1 : ‖T (x • e) - T (y • e)‖ = |x - y| := by
      rw [← dist_eq_norm, hT.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one,
        Real.norm_eq_abs]
    rw [← h1, ← (show ⟪e, T (x • e)⟫ • e = T (x • e) from hx),
      ← (show ⟪e, T (y • e)⟫ • e = T (y • e) from hy), ← sub_smul, norm_smul, he, mul_one,
      Real.norm_eq_abs])
  refine ⟨b, η, hη, ?_⟩
  have h2 : ν = (ν.map fun x : ℝ => x • e).map fun v => ⟪e, v⟫ := by
    rw [Measure.map_map mp mi]
    simp [Function.comp_def, inner_smul_right, he]
  rw [h2, ← h, Measure.map_map mT mi, Measure.map_map mp (mT.comp mi)]
  exact Measure.map_congr (hA.mono fun x hx => hg x hx)

#print axioms condExp_extra
#print axioms congruent_of_isometry
end Article
