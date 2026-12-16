import NConjecture
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance

/-! # A common-space test of the MMSE counterexample -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace MMSE.Audit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The observation sigma-algebra is a sub-sigma-algebra under which
the probability measure remains sigma-finite. The posterior satisfies
the set integral identities and attains the minimum squared loss. -/
theorem direct_cond (h : MMSE.Channel P X Z μ) (s : ℝ) :
    let Y := fun w => Real.sqrt s * X w + Z w
    let m := MeasurableSpace.comap Y (borel ℝ)
    let T := MeasureTheory.condExp m P X
    (∃ hm : m ≤ mΩ, SigmaFinite (P.trim (m:=m) hm)) ∧
    Integrable X P ∧ Integrable T P ∧ Measurable[m] T ∧
    (∀ A : Set Ω, MeasurableSet[m] A → (∫ w in A, T w ∂P) = (∫ w in A, X w ∂P)) ∧
    Integrable (fun w => (X w - T w)^2) P ∧
    (∃ g : ℝ → ℝ, Measurable g ∧ T = g ∘ Y) ∧
    ∀ g : ℝ → ℝ, Measurable g → Integrable (fun w => (X w - g (Y w))^2) P →
     (∫ w, (X w - T w)^2 ∂P) ≤ ∫ w, (X w - g (Y w))^2 ∂P := by
  have hm := (h.observation_meas s).comap_le
  have ht : SigmaFinite (P.trim hm) := inferInstance
  have hx := h.square.integrable (by norm_num)
  obtain ⟨g,hg,he,_⟩ := h.decoder s
  refine ⟨⟨hm,ht⟩,hx,integrable_condExp,stronglyMeasurable_condExp.measurable,
    fun A hA => setIntegral_condExp hm hx hA, h.loss_int s, ⟨g,hg,he⟩,?_⟩
  intro f hf hi
  let F : ℝ × ℝ → ℝ := fun z => (z.1 - f z.2)^2
  have hF : Measurable F := by unfold F; fun_prop
  obtain ⟨hfi,hfe⟩ := h.transform s hF hi
  exact (h.formula s).2.trans_le ((integral_mono (h.formula s).1 hfi
    (fun y => MMSE.minimum h.finite s y (f y))).trans_eq hfe.symm)

theorem posterior_strictly_positive (h : MMSE.Channel P X Z μ)
    (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1) (s : ℝ) :
    0 < MMSE.curve P X Z s := by
  rw [(h.formula s).2]
  refine lt_of_le_of_ne (MMSE.mmse_nonneg μ s) fun he => ?_
  obtain ⟨y,hy⟩ := ((integral_eq_zero_iff_of_nonneg
    (MMSE.risk_nonneg μ s) (h.formula s).1).mp he.symm).exists
  let c := MMSE.average μ s y
  have h0 : ∀ᵐ x : ℝ ∂μ, MMSE.K s x y * (x-c)^2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (MMSE.K_pos s x y).le
      (sq_nonneg (x-c))) (MMSE.cost_int h.finite s y c)).mp hy
  have hc : ∀ᵐ x : ℝ ∂μ, x = c := by
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (MMSE.K_pos s x y).ne'))
  have hcz := integral_congr_ae (show (fun x : ℝ => x) =ᵐ[μ] (fun _ => c) from hc)
  rw [hm,integral_const,probReal_univ,one_smul] at hcz
  have hcv := integral_congr_ae (show (fun x : ℝ => x^2) =ᵐ[μ] (fun _ => c^2)
    from hc.mono fun x hx => congrArg (·^2) hx)
  rw [hv,integral_const,probReal_univ,one_smul,← hcz] at hcv
  norm_num at hcv

theorem posterior_upper (h : MMSE.Channel P X Z μ)
    (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1) {s : ℝ} (hs : 0 ≤ s) :
    MMSE.curve P X Z s ≤ 1/(1+s) := by
  have c := MMSE.canonical h.finite
  obtain ⟨_,_,_,_,_,_,_,hmin⟩ := direct_cond c s
  have hN : MemLp (fun x : ℝ => x) 2 MMSE.noise :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hi : Integrable (fun w : ℝ × ℝ => w.1^2) (μ.prod MMSE.noise) :=
    h.finite.comp_fst _
  have hj : Integrable (fun w : ℝ × ℝ => w.2^2) (μ.prod MMSE.noise) :=
    hN.integrable_sq.comp_snd _
  have hk : Integrable (fun w : ℝ × ℝ => w.1 * w.2) (μ.prod MMSE.noise) :=
    c.indep.integrable_mul (c.square.integrable (by norm_num))
      ((hN.integrable (by norm_num)).comp_snd _)
  let g : ℝ → ℝ := fun y => Real.sqrt s * y / (1+s)
  have he : (fun w : ℝ × ℝ => (w.1 - g (Real.sqrt s * w.1 + w.2))^2) =
      fun w => (w.1^2 + s*w.2^2 - 2*Real.sqrt s*(w.1*w.2))/(1+s)^2 := by
    funext w
    dsimp only [g]
    rw [mul_add, ← mul_assoc, Real.mul_self_sqrt hs]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hs]
  have h1 := hi.add (hj.const_mul s)
  have h2 := hk.const_mul (2*Real.sqrt s)
  have h3 : Integrable (fun w : ℝ × ℝ => (w.1 - g (Real.sqrt s * w.1 + w.2))^2)
      (μ.prod MMSE.noise) := by
    rw [he]
    exact (h1.sub h2).div_const _
  have h4 := hmin g (by unfold g; fun_prop) h3
  rw [(h.formula s).2,← (c.formula s).2]
  refine h4.trans ?_
  change (∫ w : ℝ × ℝ, (w.1 - g (Real.sqrt s * w.1 + w.2))^2 ∂μ.prod MMSE.noise) ≤ _
  rw [he,integral_div]
  erw [integral_sub h1 h2, integral_add hi (hj.const_mul s),
    integral_const_mul,integral_const_mul,
    integral_fun_fst (fun x : ℝ => x^2), integral_fun_snd (fun y : ℝ => y^2),
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  rw [hm,hv,MMSE.noise,MMSE.Heat.gaussian_second]
  simp
  exact le_of_eq (by field_simp)

/-- The actual conditional loss is the minimum over all Borel estimators
with integrable squared error. This excludes an accidental equality caused
by a totalized integral outside its integrability domain. -/
theorem decoder_minimum (C : Channel P X Z μ) (s : ℝ) :
    IsLeast {r : ℝ | ∃ g : ℝ → ℝ, Measurable g ∧
      Integrable (fun ω => (X ω - g (√s * X ω + Z ω))^2) P ∧
      r = ∫ ω, (X ω - g (√s * X ω + Z ω))^2 ∂P} (curve P X Z s) := by
  obtain ⟨_,_,_,_,_,hi,⟨g,hg,he⟩,hmin⟩ := direct_cond C s
  refine ⟨⟨g,hg,?_,?_⟩,?_⟩
  · rw [he] at hi
    exact hi
  · exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
      change (X w - P[X | MeasurableSpace.comap (obs X Z s) inferInstance] w)^2 = _
      rw [show P[X | MeasurableSpace.comap (obs X Z s) inferInstance] = _ from he]
      rfl)
  · rintro _ ⟨f,hf,hfi,rfl⟩
    exact hmin f hf hfi

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma unit_variance (C : Channel P X Z μ)
    (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1) : Var[X; P] = 1 := by
  have hz := C.input.integral_eq.trans hm
  rw [variance_eq_integral C.measurable.aemeasurable,hz]
  simp only [sub_zero]
  rw [← C.input.map_eq,integral_map C.measurable.aemeasurable
    (by fun_prop)] at hv
  exact hv

end MMSE.Audit
