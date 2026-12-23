import NCFormula
import NMRepresentation

/-! # Lemma 10.1 for finite Gaussian mixtures, with the integrand defined by the complex integrals

`CompactLaw.Q` is the integrand of the article for an arbitrary law. For a mixture the library works
with the explicit expression `Mix.Q`. Here the two are identified. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Article
open SamplingLaw SamplingLaw.Component

private lemma cmul (μ : Measure ℝ) (r : ℂ) (f : ℝ → ℂ) : (∫ x, r * f x ∂μ) = r * ∫ x, f x ∂μ :=
  MeasureTheory.integral_const_mul r f

private lemma rsmul (r : ℝ) (w : ℂ) : r • w = (r:ℂ) * w := Complex.real_smul

/-- The exponential of a quadratic polynomial. -/
def quadExp (b c d : ℂ) (x : ℝ) : ℂ := Complex.exp (b*(x:ℂ)^2 + c*x + d)

section Quadratic
variable {b c d : ℂ}

lemma quadExp_cont : Continuous (quadExp b c d) := by unfold quadExp; fun_prop

lemma quadExp_shift (r x : ℝ) : ‖quadExp b (c+r) d x‖ = Real.exp (r*x) * ‖quadExp b c d x‖ := by
  rw [quadExp, quadExp, show b*(x:ℂ)^2 + (c+r)*x + d = ((r*x:ℝ):ℂ) + (b*(x:ℂ)^2 + c*x + d) by
    push_cast; ring, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal]

lemma abs_mul_quadExp (x : ℝ) :
    |x| * ‖quadExp b c d x‖ ≤ ‖quadExp b (c+(1:ℝ)) d x‖ + ‖quadExp b (c+(-1:ℝ)) d x‖ := by
  rw [quadExp_shift, quadExp_shift, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    nlinarith [Real.add_one_le_exp (1*x), Real.add_one_le_exp (-1*x), Real.exp_pos (1*x), Real.exp_pos (-1*x)]

lemma quadExp_int (hb : b.re < 0) (k : ℕ) (c : ℂ) :
    Integrable (fun x : ℝ => (x:ℂ)^k * quadExp b c d x) := by
  induction k generalizing c with
  | zero => simpa [quadExp] using integrable_cexp_quadratic' hb c d
  | succ k ih =>
    refine ((ih (c+(1:ℝ))).norm.add (ih (c+(-1:ℝ))).norm).mono'
      (((Complex.continuous_ofReal.pow _).mul quadExp_cont).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    have h := mul_le_mul_of_nonneg_left (abs_mul_quadExp (b := b) (c := c) (d := d) x)
      (pow_nonneg (abs_nonneg x) k)
    simp only [Pi.add_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |x|^(k+1) * ‖quadExp b c d x‖ = |x|^k * (|x| * ‖quadExp b c d x‖) := by ring
      _ ≤ _ := h
      _ = _ := by ring

lemma quadExp_deriv (x : ℝ) : HasDerivAt (quadExp b c d) ((2*b*x+c) * quadExp b c d x) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (b*z^2 + c*z + d))
      (Complex.exp (b*(x:ℂ)^2 + c*x + d) * (b*(2*(x:ℂ)) + c)) (x:ℂ) := by
    refine HasDerivAt.cexp ?_
    have h₁ := ((hasDerivAt_pow 2 (x:ℂ)).const_mul b).add ((hasDerivAt_id (x:ℂ)).const_mul c)
    simpa using h₁.add_const d
  convert h.comp_ofReal using 1
  rw [quadExp]; ring

lemma quadExp_one (hb : b.re < 0) :
    2*b * (∫ x : ℝ, (x:ℂ) * quadExp b c d x) + c * ∫ x : ℝ, quadExp b c d x = 0 := by
  have h₀ : Integrable (quadExp b c d) := by simpa using quadExp_int (d := d) hb 0 c
  have h₁ : Integrable (fun x : ℝ => (x:ℂ) * quadExp b c d x) := by simpa using quadExp_int (d := d) hb 1 c
  have he (x : ℝ) : (2*b*x+c) * quadExp b c d x = 2*b*((x:ℂ) * quadExp b c d x) + c * quadExp b c d x := by ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (quadExp_deriv (b := b) (c := c) (d := d))
    (by simp only [he]; exact (h₁.const_mul _).add (h₀.const_mul _)) h₀
  simp only [he] at h
  rwa [integral_add (h₁.const_mul _) (h₀.const_mul _), cmul, cmul] at h

lemma quadExp_two (hb : b.re < 0) :
    2*b * (∫ x : ℝ, (x:ℂ)^2 * quadExp b c d x) + c * (∫ x : ℝ, (x:ℂ) * quadExp b c d x) +
      ∫ x : ℝ, quadExp b c d x = 0 := by
  have h₀ : Integrable (quadExp b c d) := by simpa using quadExp_int (d := d) hb 0 c
  have h₁ : Integrable (fun x : ℝ => (x:ℂ) * quadExp b c d x) := by simpa using quadExp_int (d := d) hb 1 c
  have h₂ := quadExp_int (d := d) hb 2 c
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (x:ℂ) * quadExp b c d x)
      (2*b*((x:ℂ)^2 * quadExp b c d x) + c*((x:ℂ) * quadExp b c d x) + quadExp b c d x) x := by
    convert (hasDerivAt_id x).ofReal_comp.mul (quadExp_deriv (b := b) (c := c) (d := d) x) using 1
    simp only [id, Complex.ofReal_one]; ring
  have hs : Integrable (fun x : ℝ => 2*b*((x:ℂ)^2 * quadExp b c d x) + c*((x:ℂ) * quadExp b c d x)) :=
    (h₂.const_mul _).add (h₁.const_mul _)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hs.add h₀) h₁
  rwa [integral_add hs h₀, integral_add (h₂.const_mul _) (h₁.const_mul _), cmul, cmul] at h

end Quadratic

section Gauss
variable {v : ℝ≥0} {m : ℝ} {s z : ℂ}

/-- The density of the component times the exponential weight. -/
lemma pdf_tilt (hv : v ≠ 0) (x : ℝ) :
    (gaussianPDFReal m v x : ℂ) * CompactLaw.tilt s z x =
      ((√(2*π*v))⁻¹ : ℝ) * quadExp (-(den v s)/(2*(v:ℝ))) (z + m/(v:ℝ)) (-(m:ℂ)^2/(2*(v:ℝ))) x := by
  have h : ((v:ℝ):ℂ) ≠ 0 := by exact_mod_cast hv
  rw [gaussianPDFReal, CompactLaw.tilt, quadExp, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
    ← Complex.exp_add]
  congr 2
  unfold den
  push_cast
  field_simp
  ring

lemma neg_den (hv : v ≠ 0) (h : 0 < (den v s).re) : (-(den v s)/(2*(v:ℝ))).re < 0 := by
  have hv' : (0:ℝ) < 2*v := by positivity
  rw [show (2*((v:ℝ):ℂ)) = ((2*v:ℝ):ℂ) by push_cast; ring, Complex.div_ofReal_re, Complex.neg_re]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) hv'

lemma gauss_zero (hv : v ≠ 0) (h : 0 < (den v s).re) :
    ((√(2*π*v))⁻¹ : ℝ) * (∫ x, quadExp (-(den v s)/(2*(v:ℝ))) (z + m/(v:ℝ)) (-(m:ℂ)^2/(2*(v:ℝ))) x) =
      part v m s z := by
  have hv' : ((v:ℝ):ℂ) ≠ 0 := by exact_mod_cast hv
  have hd := den_nz h
  have hp : (0:ℝ) < 2*π*v := by positivity
  simp only [quadExp]
  rw [integral_cexp_quadratic (neg_den hv h), part, phase, free]
  have hq : (π:ℂ) / -(-(den v s)/(2*(v:ℝ))) = ((2*π*v:ℝ):ℂ) * (den v s)⁻¹ := by
    push_cast; field_simp
  have ha : (den v s).arg ≠ π := (Complex.mem_slitPlane_iff_arg.mp (Complex.mem_slitPlane_iff.mpr (.inl h))).1
  have hr : (((√(2*π*v))⁻¹ : ℝ) : ℂ) = Complex.exp (-(Real.log (2*π*v) : ℂ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le, Real.rpow_def_of_pos hp, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hq, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hp.ne') (inv_ne_zero hd)),
    Complex.log_ofReal_mul hp (inv_ne_zero hd), Complex.log_inv _ ha, hr, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold quad linear
  field_simp
  unfold den
  ring

lemma gauss_int (h : 0 < (den v s).re) (k : ℕ) :
    Integrable (fun x : ℝ => CompactLaw.tilt s z x * (x:ℂ)^k) (gaussianReal m v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]; exact integrable_dirac enorm_lt_top
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  refine ((quadExp_int (neg_den hv h) k (z + m/(v:ℝ)) (d := -(m:ℂ)^2/(2*(v:ℝ)))).const_mul
    (((√(2*π*v))⁻¹ : ℝ) : ℂ)).congr (ae_of_all _ fun x => ?_)
  simp only [toReal_gaussianPDF]
  refine Eq.trans ?_ (rsmul _ _).symm
  rw [← mul_assoc _ (CompactLaw.tilt s z x), pdf_tilt hv]; ring

/-- The three complex moments of one Gaussian component. -/
theorem gauss_moments (h : 0 < (den v s).re) :
    (∫ x : ℝ, CompactLaw.tilt s z x * (x:ℂ)^0 ∂gaussianReal m v) = part v m s z ∧
    (∫ x : ℝ, CompactLaw.tilt s z x * (x:ℂ)^1 ∂gaussianReal m v) = part v m s z * mean v m s z ∧
    (∫ x : ℝ, CompactLaw.tilt s z x * (x:ℂ)^2 ∂gaussianReal m v) =
      part v m s z * (2*quad v s + mean v m s z ^ 2) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have ht : CompactLaw.tilt s z m = part 0 m s z := by
      simp [CompactLaw.tilt, part, phase, quad, linear, free, den]; ring_nf
    have hm : mean 0 m s z = m := by simp [mean, quad, linear, den]
    have hq : quad 0 s = 0 := by simp [quad]
    simp [gaussianReal_zero_var, ht, hm, hq]
  have hv' : ((v:ℝ):ℂ) ≠ 0 := by exact_mod_cast hv
  have hd := den_nz h
  have he (k : ℕ) : (∫ x : ℝ, CompactLaw.tilt s z x * (x:ℂ)^k ∂gaussianReal m v) =
      ((√(2*π*v))⁻¹ : ℝ) * ∫ x : ℝ, (x:ℂ)^k * quadExp (-(den v s)/(2*(v:ℝ))) (z + m/(v:ℝ)) (-(m:ℂ)^2/(2*(v:ℝ))) x := by
    rw [integral_gaussianReal_eq_integral_smul hv, ← cmul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change gaussianPDFReal m v x • (CompactLaw.tilt s z x * (x:ℂ)^k) = _
    rw [rsmul, ← mul_assoc, pdf_tilt hv]; ring
  have h₀ := gauss_zero (m := m) (z := z) hv h
  have h₁ := quadExp_one (c := z + m/(v:ℝ)) (d := -(m:ℂ)^2/(2*(v:ℝ))) (neg_den hv h)
  have h₂ := quadExp_two (c := z + m/(v:ℝ)) (d := -(m:ℂ)^2/(2*(v:ℝ))) (neg_den hv h)
  rw [he, he, he]
  simp only [pow_zero, one_mul, pow_one]
  generalize (∫ x : ℝ, quadExp (-(den v s)/(2*(v:ℝ))) (z + m/(v:ℝ)) (-(m:ℂ)^2/(2*(v:ℝ))) x) = i₀ at *
  generalize (∫ x : ℝ, (x:ℂ) * quadExp (-(den v s)/(2*(v:ℝ))) (z + m/(v:ℝ)) (-(m:ℂ)^2/(2*(v:ℝ))) x) = i₁ at *
  generalize (∫ x : ℝ, (x:ℂ)^2 * quadExp (-(den v s)/(2*(v:ℝ))) (z + m/(v:ℝ)) (-(m:ℂ)^2/(2*(v:ℝ))) x) = i₂ at *
  have e₁ : i₁ = i₀ * mean v m s z := by
    unfold mean quad linear
    field_simp at h₁ ⊢
    linear_combination (-1:ℂ) * h₁
  have e₂ : i₂ = i₀ * (2*quad v s + mean v m s z ^ 2) := by
    rw [e₁] at h₂
    unfold mean quad linear at *
    field_simp at h₂ ⊢
    linear_combination (-1:ℂ) * h₂
  refine ⟨h₀, ?_, ?_⟩
  · rw [e₁, ← mul_assoc, h₀]
  · rw [e₂, ← mul_assoc, h₀]

end Gauss

variable {n : ℕ} (A : Mix n) {s z : ℂ}

lemma moment_eq (h : ∀ i, 0 < (den (A.b i) s).re) (k : ℕ) :
    CompactLaw.moment A.law k s z =
      ∑ i, (A.w i : ℂ) * ∫ x : ℝ, CompactLaw.tilt s z x * (x:ℂ)^k ∂gaussianReal (A.x i) (A.b i) := by
  rw [CompactLaw.moment, Mix.law, integral_finset_sum_measure
    fun i _ => (gauss_int (h i) k).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (A.pos i).le]
  exact rsmul _ _

/-- The integrand defined by the complex integrals (7.1) equals the explicit expression. -/
theorem mixture_integrand (h : ∀ i, 0 < (den (A.b i) s).re) :
    CompactLaw.Q A.law s z = A.Q s z := by
  rw [CompactLaw.Q, moment_eq A h, moment_eq A h, moment_eq A h, Mix.Q, Mix.likelihood, Mix.first, Mix.moment2]
  simp only [Mix.atom, (gauss_moments (h _)).1, (gauss_moments (h _)).2.1, (gauss_moments (h _)).2.2, mul_assoc]

/-- Lemma 10.1 for finite Gaussian mixtures, where variances may vanish. -/
theorem mixture_growth (a : ℝ) (ha : 0 ≤ a) :
    ∃ d C B : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ B ∧ 2*a*B < 1 ∧
      ∀ s : ℂ, ‖s-a‖ ≤ d → ∀ z : ℝ, AnalyticAt ℂ (Function.uncurry (CompactLaw.Q A.law)) (s,z) ∧
        ‖CompactLaw.Q A.law s z‖ ≤ C * Real.exp (B*z^2) := by
  obtain ⟨d, C, B, hd, hC, hB, hg, H⟩ := A.control a ha
  have hp : ∀ᶠ s : ℂ in 𝓝 (a:ℂ), ∀ i, 0 < (den (A.b i) s).re := by
    refine eventually_all.mpr fun i => ?_
    exact (Complex.continuous_re.continuousAt.comp (den_analytic (A.b i) a).continuousAt).eventually
      (lt_mem_nhds (den_pos (A.b i) ha))
  obtain ⟨e, he, hs⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨min d (e/2), C, B, lt_min hd (by positivity), hC, hB, hg, fun s h z => ?_⟩
  have h₁ : dist s (a:ℂ) < e := by
    rw [dist_eq_norm]; linarith [h.trans (min_le_right _ _)]
  obtain ⟨h₂, h₃⟩ := H s (h.trans (min_le_left _ _)) z
  rw [mixture_integrand A (hs h₁)]
  refine ⟨h₂.congr ?_, h₃⟩
  have hn : ∀ᶠ p : ℂ × ℂ in 𝓝 (s,(z:ℂ)), dist p.1 (a:ℂ) < e :=
    (continuous_fst.dist continuous_const).continuousAt.eventually (gt_mem_nhds h₁)
  filter_upwards [hn] with p hp
  exact (mixture_integrand A (hs hp)).symm

#print axioms mixture_integrand
#print axioms mixture_growth
end MMSE.Article
