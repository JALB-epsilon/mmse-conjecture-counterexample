import RConjecture

/-! # Theorem 1 as printed, and the rescaling of ambiguous tuples

`theorem_one` puts every variable of Theorem 1 on one probability space. The pair `X`, `Y` is carried
by countable sets and is chosen before the smoothing parameter `t`. `rescaling` states the last
assertion of the three-site theorem with conditional expectations on arbitrary probability spaces.
Run `lake env lean verification/TheoremOne.lean` after building. -/
open MeasureTheory ProbabilityTheory
open scoped Real NNReal

namespace Paper

/-- The minimum mean-square error `E[(X - E[X | √s X + Z])²]`. -/
noncomputable def M {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Z : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, (X ω - P[X | MeasurableSpace.comap (fun ω => √s * X ω + Z ω) inferInstance] ω) ^ 2 ∂P

/-- One law is the image of the other under `x ↦ b + ηx` with `η = 1` or `η = -1`. -/
def Congruent (μ ν : Measure ℝ) : Prop :=
  ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b + η * x)

/-- Square integrable with mean zero and variance one. -/
def Standard {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  MemLp X 2 P ∧ ∫ ω, X ω ∂P = 0 ∧ Var[X; P] = 1

/-- Theorem 1 of the paper. -/
def TheoremOne : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X Y G Z : Ω → ℝ),
    Measurable X ∧ Measurable Y ∧ Measurable G ∧ Measurable Z ∧
    HasLaw G (gaussianReal 0 1) P ∧ HasLaw Z (gaussianReal 0 1) P ∧
    IndepFun (fun ω => (X ω, Y ω)) G P ∧ IndepFun (fun ω => ((X ω, Y ω), G ω)) Z P ∧
    Standard P X ∧ Standard P Y ∧ ¬ Congruent (P.map X) (P.map Y) ∧
    (∃ S T : Set ℝ, S.Countable ∧ T.Countable ∧ P.map X Sᶜ = 0 ∧ P.map Y Tᶜ = 0) ∧
    (∀ s : ℝ, 0 ≤ s → M P X Z s = M P Y Z s) ∧
    ∀ t : ℝ, 0 < t → t < 1 →
      let U := fun ω => √(1 - t) * X ω + √t * G ω
      let V := fun ω => √(1 - t) * Y ω + √t * G ω
      Standard P U ∧ Standard P V ∧ ¬ Congruent (P.map U) (P.map V) ∧
      (∀ s : ℝ, 0 ≤ s → M P U Z s = M P V Z s) ∧
      ∀ W ∈ ({U, V} : Set (Ω → ℝ)),
        (∃ (f : ℝ → ℝ) (F : ℂ → ℂ), P.map W = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
          (∀ x, 0 < f x) ∧ (∀ x, f x ≤ (√(2 * π * t))⁻¹) ∧
          (∀ z, AnalyticAt ℂ F z) ∧ ∀ x : ℝ, F x = (f x : ℂ)) ∧
        (1 / 2 ≤ t → ∀ E : Set ℝ, MeasurableSet E →
          |(P.map W).real E - (gaussianReal 0 1).real E| ≤ 1 - t)

open MMSE MMSE.Inverse MMSE.Heat

lemma standard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (C : Channel P X Z μ)
    (h₁ : ∫ x, x ∂μ = 0) (h₂ : ∫ x, x ^ 2 ∂μ = 1) : Standard P X :=
  ⟨C.square, C.input.integral_eq.trans h₁, Audit.unit_variance C h₁ h₂⟩

/-- The law of `√(1-t) X + √t G` is a Gaussian smoothing of a dilation of the law of `X`. -/
lemma mixed_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X G : Ω → ℝ}
    {μ : Measure ℝ} (mX : Measurable X) (mG : Measurable G) (hX : HasLaw X μ P)
    (hG : HasLaw G (gaussianReal 0 1) P) (hi : IndepFun X G P) (t : ℝ≥0) :
    HasLaw (fun ω => √(1 - (t : ℝ)) * X ω + √(t : ℝ) * G ω) (smooth (dilate μ (√(1 - (t : ℝ)))) t) P := by
  refine ⟨by fun_prop, ?_⟩
  have h := (hi.comp (φ := fun x : ℝ => √(1 - (t : ℝ)) * x) (ψ := fun x : ℝ => √(t : ℝ) * x)
    (by fun_prop) (by fun_prop)).map_add_eq_map_conv_map (by fun_prop) (by fun_prop)
  have hA : P.map ((fun x : ℝ => √(1 - (t : ℝ)) * x) ∘ X) = dilate μ (√(1 - (t : ℝ))) := by
    rw [← Measure.map_map (by fun_prop) mX, hX.map_eq]; rfl
  have hB : P.map ((fun x : ℝ => √(t : ℝ) * x) ∘ G) = gaussianReal 0 t := by
    rw [← Measure.map_map (by fun_prop) mG, hG.map_eq, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.coe_injective (Real.sq_sqrt t.2)
  rw [hA, hB] at h
  exact h

theorem theorem_one : TheoremOne := by
  obtain ⟨μ, ν, hμ, hν, hi, hj, hm, hm', hv, hv', he, hn, S, T, hS, hT, cS, cT⟩ := normalized_failure
  let γ := gaussianReal 0 1
  let P : Measure (((ℝ × ℝ) × ℝ) × ℝ) := ((μ.prod ν).prod γ).prod γ
  let X := fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.1.1.1
  let Y := fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.1.1.2
  let G := fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.1.2
  let Z := fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.2
  have mX : Measurable X := by fun_prop
  have mY : Measurable Y := by fun_prop
  have mG : Measurable G := by fun_prop
  have mZ : Measurable Z := by fun_prop
  have p₁ : MeasurePreserving (Prod.fst : ((ℝ × ℝ) × ℝ) × ℝ → (ℝ × ℝ) × ℝ) P ((μ.prod ν).prod γ) :=
    measurePreserving_fst
  have p₂ : MeasurePreserving (fun ω : ((ℝ × ℝ) × ℝ) × ℝ => ω.1.1) P (μ.prod ν) :=
    measurePreserving_fst.comp p₁
  have lX : HasLaw X μ P := ⟨mX.aemeasurable, (measurePreserving_fst.comp p₂).map_eq⟩
  have lY : HasLaw Y ν P := ⟨mY.aemeasurable, (measurePreserving_snd.comp p₂).map_eq⟩
  have lG : HasLaw G γ P := ⟨mG.aemeasurable, (measurePreserving_snd.comp p₁).map_eq⟩
  have lZ : HasLaw Z γ P := ⟨mZ.aemeasurable, measurePreserving_snd.map_eq⟩
  have iZ : IndepFun (fun ω => ((X ω, Y ω), G ω)) Z P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have iG : IndepFun (fun ω => (X ω, Y ω)) G P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    exact p₁.map_eq.trans (congrArg₂ Measure.prod p₂.map_eq.symm lG.map_eq.symm)
  have cX : Channel P X Z μ := ⟨lX, lZ, iZ.comp (φ := fun q : (ℝ × ℝ) × ℝ => q.1.1) (by fun_prop) measurable_id, mX, mZ, hi⟩
  have cY : Channel P Y Z ν := ⟨lY, lZ, iZ.comp (φ := fun q : (ℝ × ℝ) × ℝ => q.1.2) (by fun_prop) measurable_id, mY, mZ, hj⟩
  refine ⟨_, inferInstance, P, inferInstance, X, Y, G, Z, mX, mY, mG, mZ, lG, lZ, iG, iZ,
    standard cX hm hv, standard cY hm' hv', by rw [lX.map_eq, lY.map_eq]; exact hn,
    ⟨S, T, hS, hT, by rw [lX.map_eq]; exact cS, by rw [lY.map_eq]; exact cT⟩,
    fun s hs => (cX.formula s).2.trans ((he s hs).trans (cY.formula s).2.symm), ?_⟩
  intro t h₀ h₁ U V
  lift t to ℝ≥0 using h₀.le
  have ht : 0 < t := by exact_mod_cast h₀
  let a := √(1 - (t : ℝ))
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr h₁)
  have hu : a ^ 2 = 1 - (t : ℝ) := Real.sq_sqrt (sub_nonneg.mpr h₁.le)
  have second {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (i : Integrable (fun x : ℝ => x ^ 2) ρ)
      (m : ∫ x, x ∂ρ = 0) (v : ∫ x, x ^ 2 ∂ρ = 1) : ∫ x, x ^ 2 ∂(dilate ρ a) = 1 - t := by
    rw [← zero_input _ (dilate_mean m a), dilate_mmse i ha, mul_zero, zero_input ρ m, v, mul_one, hu]
  have lU : HasLaw U (smooth (dilate μ a) t) P :=
    mixed_law mX mG lX lG (iG.comp measurable_fst measurable_id) t
  have lV : HasLaw V (smooth (dilate ν a) t) P :=
    mixed_law mY mG lY lG (iG.comp measurable_snd measurable_id) t
  have cU : Channel P U Z (smooth (dilate μ a) t) :=
    ⟨lU, lZ, iZ.comp (φ := fun q : (ℝ × ℝ) × ℝ => a * q.1.1 + √(t : ℝ) * q.2) (by fun_prop) measurable_id,
      by fun_prop, mZ, integrable_sq_smooth (dilate_square hi a) t⟩
  have cV : Channel P V Z (smooth (dilate ν a) t) :=
    ⟨lV, lZ, iZ.comp (φ := fun q : (ℝ × ℝ) × ℝ => a * q.1.2 + √(t : ℝ) * q.2) (by fun_prop) measurable_id,
      by fun_prop, mZ, integrable_sq_smooth (dilate_square hj a) t⟩
  refine ⟨standard cU (centered_smooth (dilate_square hi a) (dilate_mean hm a) t)
      (by rw [second_smooth (dilate_square hi a), second hi hm hv, sub_add_cancel]),
    standard cV (centered_smooth (dilate_square hj a) (dilate_mean hm' a) t)
      (by rw [second_smooth (dilate_square hj a), second hj hm' hv', sub_add_cancel]), ?_, ?_, ?_⟩
  · rw [lU.map_eq, lV.map_eq]
    exact fun h => hn (dilate_pull ha (congruent_of_smooth h))
  · intro s hs
    refine (cU.formula s).2.trans (Eq.trans ?_ (cV.formula s).2.symm)
    rw [mmse_smooth (dilate_square hi a) t hs, mmse_smooth (dilate_square hj a) t hs,
      dilate_mmse hi ha, dilate_mmse hj ha, he _ (by positivity)]
  · intro W hW
    rcases (show W = U ∨ W = V by simpa using hW) with rfl | rfl
    · rw [lU.map_eq]
      exact ⟨smooth_entire_density (dilate μ a) ht, fun h E hE =>
        close_to_normal (dilate_square hi a) (dilate_mean hm a) (second hi hm hv) h h₁.le E hE⟩
    · rw [lV.map_eq]
      exact ⟨smooth_entire_density (dilate ν a) ht, fun h E hE =>
        close_to_normal (dilate_square hj a) (dilate_mean hm' a) (second hj hm' hv') h h₁.le E hE⟩

/-- Two incongruent laws on three sites have the same error at every level of the tuple. -/
def Ambiguous {k : ℕ} (t : Fin k → ℝ) : Prop :=
  ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard = 3 ∧ ν.support.ncard = 3 ∧ ¬ Congruent μ ν ∧
    ∀ (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) (Q : Measure Ξ)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X Z : Ω → ℝ) (Y W : Ξ → ℝ),
      Measurable X → Measurable Z → HasLaw X μ P → HasLaw Z (gaussianReal 0 1) P → IndepFun X Z P →
      Measurable Y → Measurable W → HasLaw Y ν Q → HasLaw W (gaussianReal 0 1) Q → IndepFun Y W Q →
      ∀ i, M P X Z (t i) = M Q Y W (t i)

theorem rescaling {k : ℕ} {t : Fin k → ℝ} {d : ℝ} (hd : 0 < d) (h : Ambiguous t) :
    Ambiguous (fun i => d * t i) := by
  obtain ⟨μ, ν, hμ, hν, fμ, fν, nμ, nν, hc, h⟩ := h
  have cμ := canonical (finite_second fμ)
  have cν := canonical (finite_second fν)
  have e (i : Fin k) : mmse μ (t i) = mmse ν (t i) :=
    (cμ.formula (t i)).2.symm.trans ((h _ _ _ _ _ _ _ _ cμ.measurable cμ.noise_measurable cμ.input cμ.gaussian
      cμ.indep cν.measurable cν.noise_measurable cν.input cν.gaussian cν.indep i).trans (cν.formula (t i)).2)
  obtain ⟨α, β, hα, hβ, fα, fβ, nα, nβ, hd', g⟩ :=
    Audit.rescale_ambiguous hd ⟨μ, ν, hμ, hν, fμ, fν, nμ, nν, hc, e⟩
  refine ⟨α, β, hα, hβ, fα, fβ, nα, nβ, hd', ?_⟩
  intro Ω Ξ _ _ P Q _ _ X Z Y W mX mZ lX lZ i₁ mY mW lY lW i₂ i
  have C : Channel P X Z α := ⟨lX, lZ, i₁, mX, mZ, finite_second fα⟩
  have D : Channel Q Y W β := ⟨lY, lW, i₂, mY, mW, finite_second fβ⟩
  exact (C.formula _).2.trans ((g i).trans (D.formula _).2.symm)

end Paper

#print axioms Paper.theorem_one
#print axioms Paper.rescaling
