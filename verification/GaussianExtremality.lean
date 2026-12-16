import RDecision

/-!
# The Gaussian equality case at a single positive SNR

Guo, Wu, Shamai and Verdú, Proposition 15 (unit variance). The conditional
mean as a function of the observation determines the input law at each
positive SNR. The Gaussian attains the linear bound. Equality forces
the conditional mean to be linear and hence the input to be Gaussian.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal

namespace MMSE.GaussianCheck
open Heat Heat.Conditioning Heat.Information

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ}

private lemma continuous_average (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    Continuous (average μ s) := by
  have hx := (second hi).integrable (by norm_num)
  have hn : Continuous (fun y => ∫ x, K s x y * x ∂μ) := by
    apply continuous_of_dominated (F := fun y x => K s x y * x)
      (bound := fun x => Heat.Information.peak * |x|)
      (fun y => (kernel_product hx s y).aestronglyMeasurable)
    · exact fun y => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_pos _ _ _)]
        exact mul_le_mul_of_nonneg_right (K_le _ _ _) (abs_nonneg _)
    · exact hx.abs.const_mul _
    · filter_upwards with x
      simp only [K_eq]
      fun_prop
  have hd : Continuous (marginal μ s) :=
    (marginal_cont μ).comp (f := fun y => (s,y)) (by fun_prop)
  exact hn.div hd fun y => (marginal_pos μ s y).ne'

private lemma kernel_derivative (s x y : ℝ) :
    HasDerivAt (K s x) (K s x y * (√s*x - y)) y := by
  have hd := ((hasDerivAt_id' y).sub_const (√s*x))
  have he := (((hd.pow 2).neg.div_const 2).exp).const_mul ((√(2*π))⁻¹)
  simp only [show K s x = fun z => (√(2*π))⁻¹ * Real.exp (-(z-√s*x)^2/2) from
    funext (K_eq s x)]
  convert he using 1
  norm_num
  ring

/-- The score of the noisy observation is determined by its posterior mean. -/
private lemma score (hi : Integrable (fun x : ℝ => x^2) μ) (s y : ℝ) :
    HasDerivAt (marginal μ s) (marginal μ s y * (√s * average μ s y - y)) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => K s x z) (F' := fun z x => K s x z * (√s*x - z))
    (x₀ := y) (s := univ) univ_mem
    (.of_forall fun z => (kernel_sum μ _ _).1.aestronglyMeasurable)
    (kernel_sum μ s _).1 (by simp only [K_eq]; fun_prop)
    (ae_of_all _ fun x z _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_pos _ _ _), abs_sub_comm]
      exact kernel_deriv_bound _ _ _)
    (integrable_const Heat.Information.peak)
    (ae_of_all _ fun x z _ => kernel_derivative s x z)
  have hx := kernel_product ((second hi).integrable (by norm_num)) s y
  have he : (∫ x, K s x y * (√s*x - y) ∂μ) =
      marginal μ s y * (√s * average μ s y - y) := by
    rw [show (fun x => K s x y * (√s*x - y)) =
          fun x => √s * (K s x y*x) - K s x y*y by funext x; ring,
        integral_sub (hx.const_mul _) ((kernel_sum μ _ _).1.mul_const _),
        integral_const_mul, integral_mul_const, marginal, average]
    have hp := (kernel_sum μ s y).2.ne'
    field_simp
  rw [← he]
  exact h.2

private lemma marginal_eq (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (h : average μ s = average ν s) :
    marginal μ s = marginal ν s := by
  let f := fun y => marginal μ s y / marginal ν s y
  have hd (y : ℝ) : HasDerivAt f 0 y := by
    have he := (score hi s y).div (score hj s y) (marginal_pos ν _ _).ne'
    rw [h] at he
    convert he using 1
    ring
  have hc (y : ℝ) : f y = f 0 :=
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y 0
  have he : marginal μ s = fun y => f 0 * marginal ν s y :=
    funext fun y => (div_eq_iff (marginal_pos ν _ _).ne').mp (hc y)
  have hm := (marginal_integral hi s).2
  rw [he, integral_const_mul, (marginal_integral hj s).2, mul_one] at hm
  simpa only [hm, one_mul] using he

open Inverse (dilate)

private lemma output (hi : Integrable (fun x : ℝ => x^2) μ)
    (s : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (smooth (dilate μ (√s)) 1).real A = ∫ y, marginal μ s y * A.indicator 1 y := by
  let Y := obs (Prod.fst : ℝ × ℝ → ℝ) Prod.snd s
  have hm : Measurable Y := (canonical hi).observation_meas s
  have hp : smooth (dilate μ (√s)) 1 = (μ.prod noise).map Y := by
    have h := Measure.map_prod_map μ noise
      (show Measurable (fun x : ℝ => √s*x) by fun_prop) measurable_id
    rw [Measure.map_id] at h
    unfold smooth Measure.conv dilate
    rw [h, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let g : ℝ → ℝ := A.indicator 1
  have hg : Measurable g := measurable_one.indicator hA
  have hind : (fun w => g (Y w)) = (Y ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ) := by
    ext w
    by_cases hw : Y w ∈ A
    · exact (indicator_of_mem hw _).trans
        (indicator_of_mem (show w ∈ Y ⁻¹' A from hw) (1 : ℝ × ℝ → ℝ)).symm
    · exact (indicator_of_notMem hw _).trans
        (indicator_of_notMem (show w ∉ Y ⁻¹' A from hw) _).symm
  have ht : Integrable (fun w => g (Y w)) (μ.prod noise) := by
    rw [hind]
    exact (integrable_const (1:ℝ)).indicator (hm hA)
  have he := ((canonical hi).transform s (F := fun w => g w.2)
    (hg.comp measurable_snd) ht).2
  change (∫ w, g (Y w) ∂μ.prod noise) = ∫ y, ∫ x, K s x y * g y ∂μ at he
  rw [hind, integral_indicator_one (hm hA)] at he
  rw [hp, Measure.real_def, Measure.map_apply hm hA, ← Measure.real_def, he]
  exact integral_congr_ae <| ae_of_all _ fun y => integral_mul_const (g y) (fun x => K s x y)

/-- Equal posterior means almost everywhere in the observation at one positive
SNR determine the input measure exactly. -/
theorem posterior_identifies (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (hs : 0 < s)
    (h : average μ s =ᵐ[volume] average ν s) : μ = ν := by
  have ha := (Continuous.ae_eq_iff_eq volume
    (continuous_average hi s) (continuous_average hj s)).mp h
  have hm := marginal_eq hi hj ha
  have he : smooth (dilate μ (√s)) 1 = smooth (dilate ν (√s)) 1 := by
    ext A hA
    have hA' := output hi s hA
    rw [hm, ← output hj s hA] at hA'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hA'
  have hd : dilate μ (√s) = dilate ν (√s) := by
    have hh := map_of_smooth_map (b := 0) (η := 1) (t := 1) (μ := dilate ν (√s))
      (ν := dilate μ (√s)) (.inl rfl) (by simpa [id_def] using he)
    simpa [id_def] using hh
  unfold dilate at hd
  have hp := congrArg (Measure.map (fun y => y / √s)) hd
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    show (fun y : ℝ => y/√s) ∘ (fun x => √s*x) = id by
      funext x; exact mul_div_cancel_left₀ x (Real.sqrt_pos.mpr hs).ne',
    Measure.map_id, Measure.map_id] at hp
  exact hp

/-- Compute the loss of the linear decoder before using optimality. -/
private lemma linear_integral (hμ : Integrable (fun x : ℝ => x^2) μ)
    (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1) (hs : 0 ≤ s) :
    let g := fun y => √s*y/(1+s)
    Integrable (fun y => cost μ s y (g y)) ∧
    (∫ y, cost μ s y (g y)) = 1/(1+s) := by
  have c := canonical hμ
  have hN : MemLp (fun x : ℝ => x) 2 noise :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hi : Integrable (fun w : ℝ × ℝ => w.1^2) (μ.prod noise) :=
    hμ.comp_fst _
  have hj : Integrable (fun w : ℝ × ℝ => w.2^2) (μ.prod noise) :=
    hN.integrable_sq.comp_snd _
  have hk : Integrable (fun w : ℝ × ℝ => w.1 * w.2) (μ.prod noise) :=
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
      (μ.prod noise) := by
    rw [he]
    exact (h1.sub h2).div_const _
  have ht := c.transform s (F := fun w => (w.1 - g w.2)^2) (by unfold g; fun_prop) h3
  refine ⟨ht.1, ht.2.symm.trans ?_⟩
  change (∫ w : ℝ × ℝ, (w.1 - g (Real.sqrt s * w.1 + w.2))^2 ∂μ.prod noise) = _
  rw [he,integral_div]
  erw [integral_sub h1 h2, integral_add hi (hj.const_mul s),
    integral_const_mul,integral_const_mul,
    integral_fun_fst (fun x : ℝ => x^2), integral_fun_snd (fun y : ℝ => y^2),
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  rw [hm,hv,noise,Heat.gaussian_second]
  simp
  field_simp

private lemma linear_posterior (hi : Integrable (fun x : ℝ => x^2) μ)
    (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1) (hs : 0 ≤ s)
    (he : mmse μ s = 1/(1+s)) : average μ s =ᵐ[volume] fun y => √s*y/(1+s) := by
  let g := fun y => √s*y/(1+s)
  obtain ⟨hg,hv'⟩ := linear_integral hi hm hv hs
  have hc := (integral_eq_iff_of_ae_le (risk_int hi s) hg
    (ae_of_all _ fun y => minimum hi s y (g y))).mp (he.trans hv'.symm)
  filter_upwards [hc] with y hy
  change risk μ s y = cost μ s y (g y) at hy
  rw [complete_square hi, eq_comm, add_eq_left] at hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left
    (kernel_sum μ s y).2.ne'))

private lemma gaussian_mmse (hs : 0 ≤ s) : mmse noise s = 1/(1+s) := by
  have h : Integrable (fun x : ℝ => x^2) (Measure.dirac (0:ℝ)) :=
    integrable_dirac enorm_lt_top
  have he := mmse_smooth h 1 hs
  have hz (r : ℝ) : mmse (Measure.dirac (0:ℝ)) r = 0 := by
    simp [mmse, risk, cost, average]
  simpa [smooth, noise, hz] using he

/-- Proposition 15 of Guo et al. for a centered input of variance one.
The equality characterization requires a strictly positive signal level. -/
theorem gaussian_extremality (hi : Integrable (fun x : ℝ => x^2) μ)
    (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1) (hs : 0 < s) :
    mmse μ s ≤ 1/(1+s) ∧ (mmse μ s = 1/(1+s) ↔ μ = gaussianReal 0 1) := by
  have c := canonical hi
  refine ⟨(c.formula s).2.symm.trans_le (Audit.posterior_upper c hm hv hs.le), ?_, ?_⟩
  · intro he
    have hg : Integrable (fun x : ℝ => x^2) noise :=
      (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
    have ha := linear_posterior hg (by simp [noise]) (by simp [noise, gaussian_second])
      hs.le (gaussian_mmse hs.le)
    exact posterior_identifies hi hg hs ((linear_posterior hi hm hv hs.le he).trans ha.symm)
  · rintro rfl
    exact gaussian_mmse hs.le

/-- For any two distinct standardized laws an agreement even at one positive
signal level is strictly below the Gaussian bound. The statement uses
conditional expectations on the two canonical probability spaces. -/
theorem distinct_equal_risks (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (hm : (∫ x, x ∂μ) = 0) (hn : (∫ x, x ∂ν) = 0)
    (hv : (∫ x, x^2 ∂μ) = 1) (hw : (∫ x, x^2 ∂ν) = 1)
    (hne : μ ≠ ν) (hs : 0 < s) :
    let P := μ.prod (gaussianReal 0 1)
    let Q := ν.prod (gaussianReal 0 1)
    let X := fun w : ℝ × ℝ => w.1
    let Y := fun w : ℝ × ℝ => √s * w.1 + w.2
    let m := MeasurableSpace.comap Y (borel ℝ)
    let u := ∫ w, (X w - P[X | m] w)^2 ∂P
    let v := ∫ w, (X w - Q[X | m] w)^2 ∂Q
    u = v → μ ≠ gaussianReal 0 1 ∧ ν ≠ gaussianReal 0 1 ∧
      0 < u ∧ u < 1/(1+s) ∧ 0 < v ∧ v < 1/(1+s) := by
  change curve (μ.prod noise) Prod.fst Prod.snd s = curve (ν.prod noise) Prod.fst Prod.snd s → _
  intro he
  have hc := canonical hi
  have hd := canonical hj
  have h : mmse μ s = mmse ν s := (hc.formula s).2.symm.trans (he.trans (hd.formula s).2)
  obtain ⟨hub,heμ⟩ := gaussian_extremality hi hm hv hs
  have heν := (gaussian_extremality hj hn hw hs).2
  have hlt : mmse μ s < 1/(1+s) := hub.lt_of_ne fun e =>
    hne ((heμ.mp e).trans (heν.mp (h.symm.trans e)).symm)
  have hl : curve (μ.prod noise) Prod.fst Prod.snd s < 1/(1+s) :=
    (hc.formula s).2.trans_lt hlt
  exact ⟨fun e => hlt.ne (heμ.mpr e), fun e => hlt.ne (h.trans (heν.mpr e)),
    Audit.posterior_strictly_positive hc hm hv s, hl,
    Audit.posterior_strictly_positive hd hn hw s, he.symm.trans_lt hl⟩

#print axioms posterior_identifies
#print axioms gaussian_extremality
#print axioms distinct_equal_risks

end MMSE.GaussianCheck
