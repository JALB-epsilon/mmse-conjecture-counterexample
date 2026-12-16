import NConjecture

/-! # Centering, unit variance and eighth-order MMSE contact for three sites -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology Real

namespace MMSE.Audit

private lemma spectral_integral {p : Three.Triple ℝ} (A : Three.Spectrum p) (f : ℝ → ℝ) :
    (∫ x, f x ∂A.law) = ∑ x ∈ A.S, p.w x * f x := by
  have h (x : ℝ) (_ : x ∈ A.S) :
      Integrable f (ENNReal.ofReal (p.w x) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [Three.Spectrum.law, atomic, integral_finset_sum_measure h]
  exact Finset.sum_congr rfl fun x _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (A.positive_weight x).le,
      smul_eq_mul]

private lemma normalized {p : Three.Triple ℝ} (A : Three.Spectrum p) :
    (∫ x, x ∂A.law) = 0 ∧ (∫ x, x^2 ∂A.law) = 1 := by
  refine ⟨(spectral_integral A id).trans A.mean, ?_⟩
  rw [spectral_integral]
  have he (x : ℝ) : p.w x * x^2 = p.w x * p.quad x + p.a * (p.w x * x) + p.w x := by
    unfold Three.Triple.quad
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, A.quadratic, A.mean, A.total,
    mul_zero, zero_add]

/-- Two distinct normalized three-site laws with equal coefficients through order seven.
The ratio of their MMSE difference to the eighth power tends to a number in (-139,-138)
for observations on arbitrary probability spaces with independent standard Gaussian noise. -/
theorem normalized_three_site_example :
    ∃ (μ ν : Measure ℝ) (c : ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      ¬(∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x)) ∧
      -139 < c ∧ c < -138 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X Z : Ω → ℝ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {Y W : Ξ → ℝ}, Measurable X → Measurable Z → HasLaw X μ P →
        HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P → Measurable Y → Measurable W →
        HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
      let f := fun s : ℝ => fun ω =>
        (X ω - P[X | MeasurableSpace.comap (fun ω => √s*X ω + Z ω) inferInstance] ω)^2
      let g := fun s : ℝ => fun ω =>
        (Y ω - Q[Y | MeasurableSpace.comap (fun ω => √s*Y ω + W ω) inferInstance] ω)^2
      (∀ s : ℝ, 0 ≤ s → Integrable (f s) P ∧ Integrable (g s) Q) ∧
      Tendsto (fun s : ℝ => ((∫ ω, f s ω ∂P) - (∫ ω, g s ω ∂Q))/s^8) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨p,q,c,hp,hq,hl,hu,h,hc⟩ := Three.arithmetic
  obtain ⟨A⟩ := Three.Triple.spectrum hp
  obtain ⟨B⟩ := Three.Triple.spectrum hq
  have ht := A.measured B h hc
  obtain ⟨hA₁,hA₂⟩ := normalized A
  obtain ⟨hB₁,hB₂⟩ := normalized B
  have hi := finite_second A.finite
  have hj := finite_second B.finite
  refine ⟨A.law,B.law,c,A.probability,B.probability,A.finite,B.finite,A.ncard,B.ncard,
    hi,hj,hA₁,hB₁,hA₂,hB₂,?_,hl,hu,?_⟩
  · intro he
    rw [finite_invariant A.finite he] at ht
    simp only [sub_self,zero_div] at ht
    have hz : c = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    linarith only [hu,hz]
  intro Ω _ P _ X Z Ξ _ Q _ Y W hX hZ hx hz hind hY hW hy hw hind' f g
  have C : Channel P X Z A.law := ⟨hx,hz,hind,hX,hZ,hi⟩
  have D : Channel Q Y W B.law := ⟨hy,hw,hind',hY,hW,hj⟩
  exact ⟨fun s _ => ⟨C.loss_int s,D.loss_int s⟩, ht.congr fun s =>
    congrArg (· /s^8) (congrArg₂ (· - ·) (C.formula s).2.symm (D.formula s).2.symm)⟩

open Inverse

/-- A common positive rescaling preserves ambiguity of a sampling design. -/
theorem rescale_ambiguous {k : ℕ} {t : Fin k → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      ¬congruent μ ν ∧ ∀ i, mmse μ (t i) = mmse ν (t i)) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧
      ¬congruent μ ν ∧ ∀ i, mmse μ (d*t i) = mmse ν (d*t i) := by
  obtain ⟨μ,ν,hμ,hν,hf,hg,hm,hn,he,h⟩ := h
  let a := √(d⁻¹)
  have ha : 0 < a := Real.sqrt_pos.mpr (inv_pos.mpr hd)
  have hcard {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hr : ρ.support.Finite) :
      (dilate ρ a).support.Finite ∧ (dilate ρ a).support.ncard = ρ.support.ncard := by
    have hi : Function.Injective (fun x : ℝ => a*x) := fun _ _ => mul_left_cancel₀ ha.ne'
    rw [dilate,mapped_finite hr.coe_toFinset.symm (by fun_prop) hi]
    refine ⟨Finset.finite_toSet _,?_⟩
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hi,← Set.ncard_coe_finset,
      hr.coe_toFinset]
  refine ⟨dilate μ a,dilate ν a,inferInstance,inferInstance,(hcard hf).1,(hcard hg).1,
    (hcard hf).2.trans hm,(hcard hg).2.trans hn,mt (dilate_pull ha) he,?_⟩
  intro i
  rw [dilate_mmse (finite_second hf) ha,dilate_mmse (finite_second hg) ha,
    show a^2=d⁻¹ from Real.sq_sqrt (inv_pos.mpr hd).le,inv_mul_cancel_left₀ hd.ne',h]

end MMSE.Audit
