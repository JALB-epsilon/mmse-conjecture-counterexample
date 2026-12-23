import JournalNoise
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Remark 3.5: laws carried by a line in a space of higher dimension -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace Journal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}

/-- The standard Gaussian law on the coordinates. -/
abbrev stdNoise (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The first coordinate vector. -/
abbrev axis (k : ℕ) : EuclideanSpace ℝ (Fin (k+1)) := EuclideanSpace.single 0 1

/-- The observation `√s (X,0,…,0) + N`. -/
def vobs (X : Ω → ℝ) (N : Ω → Fin (k+1) → ℝ) (s : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin (k+1)) :=
  √s • (X ω • axis k) + WithLp.toLp 2 (N ω)

lemma indep_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {A : Ω → β} {B : Ω → γ} (hX : Measurable X) (hA : Measurable A) (hB : Measurable B)
    (h₁ : IndepFun X (fun ω => (A ω, B ω)) P) (h₂ : IndepFun A B P) :
    IndepFun (fun ω => (X ω, A ω)) B P := by
  have hAB := hA.prodMk hB
  have hXA := hX.prodMk hA
  have := Measure.isProbabilityMeasure_map (μ := P) hX.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hA.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hB.aemeasurable
  have e₁ := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hAB.aemeasurable).mp h₁
  have e₂ := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp h₂
  have h₃ : IndepFun X A P := h₁.comp measurable_id measurable_fst
  have e₃ := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hA.aemeasurable).mp h₃
  rw [indepFun_iff_map_prod_eq_prod_map_map hXA.aemeasurable hB.aemeasurable, e₃]
  have m := (measurePreserving_prodAssoc (P.map X) (P.map A) (P.map B)).symm
  rw [← m.map_eq, ← e₂, ← e₁, Measure.map_map m.measurable (hX.prodMk hAB)]
  rfl

/-- The first coordinate of the noise is standard Gaussian and independent of `X`, and the other
coordinates are independent of the first coordinate of the input and of the observation. -/
lemma split_noise {X : Ω → ℝ} {N : Ω → Fin (k+1) → ℝ} (hX : Measurable X) (hN : Measurable N)
    (law : P.map N = stdNoise (k+1)) (ind : IndepFun X N P) :
    P.map (fun ω => N ω 0) = gaussianReal 0 1 ∧ IndepFun X (fun ω => N ω 0) P ∧
      IndepFun (fun ω => (X ω, N ω 0)) (fun ω (i : Fin k) => N ω i.succ) P := by
  let f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have mp : MeasurePreserving f (stdNoise (k+1)) ((gaussianReal 0 1).prod (stdNoise k)) :=
    measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0
  have m0 : Measurable fun ω => N ω 0 := (measurable_pi_apply 0).comp hN
  have mW : Measurable fun ω (i : Fin k) => N ω i.succ :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp hN
  have e : P.map (fun ω => (N ω 0, fun i : Fin k => N ω i.succ)) =
      (gaussianReal 0 1).prod (stdNoise k) := by
    rw [← mp.map_eq, ← law, Measure.map_map mp.measurable hN]
    rfl
  have a₁ : P.map (fun ω => N ω 0) = gaussianReal 0 1 := by
    have h := congrArg (Measure.map Prod.fst) e
    rw [Measure.map_map measurable_fst (m0.prodMk mW), Measure.map_fst_prod, measure_univ,
      one_smul] at h
    exact h
  have a₂ : P.map (fun ω (i : Fin k) => N ω i.succ) = stdNoise k := by
    have h := congrArg (Measure.map Prod.snd) e
    rw [Measure.map_map measurable_snd (m0.prodMk mW), Measure.map_snd_prod, measure_univ,
      one_smul] at h
    exact h
  have i₁ : IndepFun X (fun ω => (N ω 0, fun i : Fin k => N ω i.succ)) P :=
    ind.comp measurable_id mp.measurable
  have i₂ : IndepFun (fun ω => N ω 0) (fun ω (i : Fin k) => N ω i.succ) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map m0.aemeasurable mW.aemeasurable, e, a₁, a₂]
  exact ⟨a₁, ind.comp measurable_id (measurable_pi_apply 0), indep_assoc hX m0 mW i₁ i₂⟩

/-- The MMSE of `(X,0,…,0)` in standard Gaussian noise is the MMSE of `X`. -/
theorem vector_mmse {X : Ω → ℝ} {N : Ω → Fin (k+1) → ℝ} (hX : Measurable X) (hi : Integrable X P)
    (hN : Measurable N) (law : P.map N = stdNoise (k+1)) (ind : IndepFun X N P) (s : ℝ) :
    ∫ ω, ‖X ω • axis k - (P[fun ω => X ω • axis k |
        MeasurableSpace.comap (vobs X N s) inferInstance]) ω‖ ^ 2 ∂P =
      ∫ ω, (X ω - (P[X | MeasurableSpace.comap (fun ω => √s * X ω + N ω 0) inferInstance]) ω) ^ 2 ∂P := by
  let Y : Ω → ℝ := fun ω => √s * X ω + N ω 0
  let W : Ω → Fin k → ℝ := fun ω i => N ω i.succ
  have hY : Measurable Y := (hX.const_mul _).add ((measurable_pi_apply 0).comp hN)
  have hW : Measurable W := measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp hN
  let ψ : ℝ × (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (k+1)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (k+1) → ℝ))
  have ho : vobs X N s = ψ ∘ fun ω => (Y ω, W ω) := by
    funext ω
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [vobs, ψ, Y]
    · simp [vobs, ψ, W]
  have hc : MeasurableSpace.comap (vobs X N s) inferInstance =
      MeasurableSpace.comap (fun ω => (Y ω, W ω)) inferInstance := by
    rw [ho, ← MeasurableSpace.comap_comp, ψ.measurableEmbedding.comap_eq]
  have hind : IndepFun (fun ω => (X ω, Y ω)) W P :=
    (split_noise hX hN law ind).2.2.comp
      (φ := fun p : ℝ × ℝ => (p.1, √s * p.1 + p.2)) (by fun_prop) measurable_id
  have h₁ := condExp_extra hX hi hY hW hind
  have h₂ := (ContinuousLinearMap.toSpanSingleton ℝ (axis k)).comp_condExp_comm
    (m := MeasurableSpace.comap (vobs X N s) inferInstance) hi
  refine integral_congr_ae ?_
  rw [hc] at h₂ ⊢
  filter_upwards [h₁, h₂] with ω a b
  have b' : (P[fun ω => X ω • axis k | MeasurableSpace.comap (fun ω => (Y ω, W ω)) inferInstance]) ω =
      (P[X | MeasurableSpace.comap (fun ω => (Y ω, W ω)) inferInstance]) ω • axis k := b.symm
  rw [b', a, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show ‖axis k‖ = 1 by simp, one_pow, mul_one]

/-- An isometry of the space cannot map one of the two laws to the other if they are not congruent. -/
theorem vector_incongruent {μ ν : Measure ℝ}
    (h : ∀ b η : ℝ, η = 1 ∨ η = -1 → ν ≠ μ.map fun x => b + η * x)
    {T : EuclideanSpace ℝ (Fin (k+1)) → EuclideanSpace ℝ (Fin (k+1))} (hT : Isometry T) :
    (μ.map fun x : ℝ => x • axis k).map T ≠ ν.map fun x : ℝ => x • axis k := by
  intro e
  obtain ⟨b, η, hη, he⟩ := congruent_of_isometry (by simp) hT e
  exact h b η hη he

/-! ### Entropy -/

/-- The density of the heat flow at time `t` on the line. -/
def lineDensity (ρ : Measure ℝ) (t y : ℝ) : ℝ := ∫ x, gaussianPDFReal x t.toNNReal y ∂ρ

/-- The density of the heat flow at time `t` started from the law on the first axis. -/
def spaceDensity (ρ : Measure ℝ) (t : ℝ) (y : Fin (k+1) → ℝ) : ℝ :=
  ∫ x, ∏ i, gaussianPDFReal ((x • axis k) i) t.toNNReal (y i) ∂ρ

/-- The density of the remaining coordinates. -/
def restDensity (k : ℕ) (t : ℝ) (y : Fin k → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 t.toNNReal (y i)

lemma density_split (ρ : Measure ℝ) (t : ℝ) (y : Fin (k+1) → ℝ) :
    spaceDensity ρ t y = lineDensity ρ t (y 0) * restDensity k t fun i => y i.succ := by
  rw [spaceDensity, lineDensity, restDensity, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Fin.prod_univ_succ]
  simp

lemma rest_int (k : ℕ) (t : ℝ) : Integrable (restDensity k t) :=
  Integrable.fintype_prod (f := fun _ : Fin k => gaussianPDFReal 0 t.toNNReal)
    fun _ => integrable_gaussianPDFReal _ _

lemma rest_one (k : ℕ) {t : ℝ} (ht : 0 < t) : ∫ y, restDensity k t y = 1 := by
  unfold restDensity
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin k => gaussianPDFReal 0 t.toNNReal)]
  simp [integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr ht).ne']

lemma rest_log (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable fun y => restDensity k t y * Real.log (restDensity k t y) := by
  have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let G := gaussianPDFReal 0 t.toNNReal
  have hG : Integrable fun x => G x * Real.log (G x) := by
    have h1 : Integrable fun x : ℝ => G x * x ^ 2 := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := t.toNNReal) 2).integrable_sq
      rw [gaussianReal_of_var_ne_zero _ hv] at h
      have h' := (integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun x => gaussianPDF_lt_top)).mp h
      refine h'.congr (ae_of_all _ fun x => ?_)
      simp [G, toReal_gaussianPDF, mul_comm]
    have h2 : Integrable G := integrable_gaussianPDFReal _ _
    refine ((h2.const_mul (Real.log (√(2 * π * t.toNNReal))⁻¹)).sub
      (h1.const_mul (1 / (2 * t.toNNReal)))).congr (ae_of_all _ fun x => ?_)
    have h3 : Real.log (G x) = Real.log (√(2 * π * t.toNNReal))⁻¹ + -(x - 0) ^ 2 / (2 * t.toNNReal) := by
      have h4 : (√(2 * π * t.toNNReal))⁻¹ ≠ 0 := by positivity
      rw [show G x = (√(2 * π * t.toNNReal))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * t.toNNReal)) from rfl,
        Real.log_mul h4 (Real.exp_pos _).ne', Real.log_exp]
    simp only [Pi.sub_apply]
    rw [h3]
    ring
  have hs (y : Fin k → ℝ) : restDensity k t y * Real.log (restDensity k t y) =
      ∑ i, ∏ j, (if j = i then fun x => G x * Real.log (G x) else G) (y j) := by
    have h1 : Real.log (restDensity k t y) = ∑ i, Real.log (G (y i)) :=
      Real.log_prod fun i _ => (gaussianPDFReal_pos _ _ _ hv).ne'
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 (j : Fin k) : (if j = i then fun x => G x * Real.log (G x) else G) (y j) =
        G (y j) * if j = i then Real.log (G (y j)) else 1 := by
      split_ifs <;> simp
    simp only [h2, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rfl
  simp only [hs]
  refine integrable_finset_sum _ fun i _ => Integrable.fintype_prod fun j => ?_
  split_ifs
  · exact hG
  · exact integrable_gaussianPDFReal _ _

/-- The entropy of the heat flow in the space is the sum of the entropy on the line and of a term
that does not depend on the law. -/
theorem vector_entropy (ρ : Measure ℝ) {t : ℝ} (ht : 0 < t) (h₀ : Integrable (lineDensity ρ t))
    (h₁ : ∫ y, lineDensity ρ t y = 1)
    (h₂ : Integrable fun y => lineDensity ρ t y * Real.log (lineDensity ρ t y)) :
    -∫ y : Fin (k+1) → ℝ, spaceDensity ρ t y * Real.log (spaceDensity ρ t y) =
      -(∫ y, lineDensity ρ t y * Real.log (lineDensity ρ t y)) +
        -∫ y, restDensity k t y * Real.log (restDensity k t y) := by
  let D := lineDensity ρ t
  let G := restDensity k t
  let F : ℝ × (Fin k → ℝ) → ℝ := fun p => D p.1 * G p.2 * Real.log (D p.1 * G p.2)
  have mp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have a : ∫ y : Fin (k+1) → ℝ, spaceDensity ρ t y * Real.log (spaceDensity ρ t y) = ∫ p, F p := by
    rw [← mp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [density_split]
    rfl
  have b (p : ℝ × (Fin k → ℝ)) : F p = D p.1 * Real.log (D p.1) * G p.2 +
      D p.1 * (G p.2 * Real.log (G p.2)) := by
    by_cases h : D p.1 = 0
    · simp [F, h]
    by_cases h' : G p.2 = 0
    · simp [F, h']
    simp only [F, Real.log_mul h h']
    ring
  have i₁ : Integrable fun p : ℝ × (Fin k → ℝ) => D p.1 * Real.log (D p.1) * G p.2 :=
    h₂.mul_prod (rest_int k t)
  have i₂ : Integrable fun p : ℝ × (Fin k → ℝ) => D p.1 * (G p.2 * Real.log (G p.2)) :=
    h₀.mul_prod (rest_log k ht)
  rw [a]
  simp only [b]
  rw [integral_add i₁ i₂]
  erw [integral_prod_mul (fun x => D x * Real.log (D x)) G, integral_prod_mul D fun y => G y * Real.log (G y)]
  rw [rest_one k ht, h₁]
  ring

#print axioms vector_mmse
#print axioms vector_incongruent
#print axioms vector_entropy
end Journal
