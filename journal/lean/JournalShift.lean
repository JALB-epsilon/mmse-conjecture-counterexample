import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Lemma 2.6: moving the line of integration, and the loss in the weighted norm -/
noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology
open Complex (I)

namespace Journal

/-- A line integral can be moved vertically if the integrand tends to zero uniformly in the strip. -/
theorem line_shift {g : ℂ → ℂ} {v : ℝ}
    (hd : ∀ z : ℂ, |z.im| ≤ |v| → DifferentiableAt ℂ g z)
    (h0 : ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, |z.im| ≤ |v| → T ≤ |z.re| → ‖g z‖ ≤ ε)
    (hi : Integrable fun x : ℝ => g x) (hv : Integrable fun x : ℝ => g (x + v * I)) :
    (∫ x : ℝ, g x) = ∫ x : ℝ, g (x + v * I) := by
  have near {y : ℝ} (hy : y ∈ uIcc 0 v) : |y| ≤ |v| := by
    rcases le_total 0 v with h | h
    · rw [uIcc_of_le h] at hy
      rw [abs_of_nonneg hy.1, abs_of_nonneg h]; exact hy.2
    · rw [uIcc_of_ge h] at hy
      rw [abs_of_nonpos hy.2, abs_of_nonpos h]; linarith [hy.1]
  have rect (T : ℝ) : ((∫ x in (-T)..T, g x) - ∫ x in (-T)..T, g (x + v * I)) =
      I * (∫ y in (0:ℝ)..v, g ((-T : ℝ) + y * I)) - I * ∫ y in (0:ℝ)..v, g ((T : ℝ) + y * I) := by
    have h₁ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨-T, 0⟩ ⟨T, v⟩ (by
      intro z hz
      exact (hd z (near (Complex.mem_reProdIm.mp hz).2)).differentiableWithinAt)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at h₁
    have h : (((∫ x in (-T)..T, g x) - ∫ x in (-T)..T, g (x + v * I)) +
        I * ∫ y in (0:ℝ)..v, g ((T : ℝ) + y * I)) -
        I * (∫ y in (0:ℝ)..v, g ((-T : ℝ) + y * I)) = 0 := h₁
    linear_combination h
  have side {σ : ℝ} (hσ : |σ| = 1) :
      Tendsto (fun T : ℝ => ∫ y in (0:ℝ)..v, g ((σ * T : ℝ) + y * I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨T, hT⟩ := h0 (ε / (|v| + 1)) (by positivity)
    refine ⟨max T 0, fun t ht => ?_⟩
    rw [dist_zero_right]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => g ((σ * t : ℝ) + y * I)) (a := 0) (b := v) (C := ε / (|v| + 1)) (by
        intro y hy
        apply hT
        · simpa using near (uIoc_subset_uIcc hy)
        · have : 0 ≤ t := (le_max_right _ _).trans ht
          simpa [abs_mul, hσ, abs_of_nonneg this] using (le_max_left _ _).trans ht)
    refine hb.trans_lt ?_
    rw [sub_zero, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg v]
  have lim := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral hv tendsto_neg_atTop_atBot tendsto_id)
  have lim' := ((side (σ := -1) (by simp)).const_mul I).sub ((side (σ := 1) (by simp)).const_mul I)
  simp only [neg_mul, one_mul, mul_zero, sub_zero] at lim'
  exact sub_eq_zero.mp (tendsto_nhds_unique lim (lim'.congr fun T => (rect T).symm))

lemma kernel_norm (u η x v : ℝ) :
    ‖Complex.exp (-I * (u + η * I) * (x + v * I))‖ = Real.exp (u * v) * Real.exp (η * x) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp

/-- The bound for the Fourier transform on the line of height `η`. -/
theorem shift_bound {f : ℂ → ℂ} {θ η : ℝ} (hθ : 0 < θ)
    (hd : ∀ z : ℂ, |z.im| ≤ θ → DifferentiableAt ℂ f z)
    (h0 : ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, |z.im| ≤ θ → T ≤ |z.re| → Real.exp (η * z.re) * ‖f z‖ ≤ ε)
    (hi : ∀ v ∈ ({0, θ, -θ} : Set ℝ), Integrable fun x : ℝ => Real.exp (η * x) * ‖f (x + v * I)‖)
    (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (-I * (u + η * I) * x) * f x‖ ≤ Real.exp (-θ * |u|) *
      max (∫ x : ℝ, Real.exp (η * x) * ‖f (x + θ * I)‖)
        (∫ x : ℝ, Real.exp (η * x) * ‖f (x + (-θ : ℝ) * I)‖) := by
  let g : ℂ → ℂ := fun z => Complex.exp (-I * (u + η * I) * z) * f z
  have gd (z : ℂ) (hz : |z.im| ≤ θ) : DifferentiableAt ℂ g z := by
    have := hd z hz
    fun_prop
  have gn (x v : ℝ) : ‖g (x + v * I)‖ = Real.exp (u * v) * (Real.exp (η * x) * ‖f (x + v * I)‖) := by
    rw [norm_mul, kernel_norm, mul_assoc]
  have gi (v : ℝ) (hv : v ∈ ({0, θ, -θ} : Set ℝ)) : Integrable fun x : ℝ => g (x + v * I) := by
    have ha : |v| ≤ θ := by
      rcases hv with rfl | rfl | rfl
      · simpa using hθ.le
      · exact (abs_of_pos hθ).le
      · rw [abs_neg, abs_of_pos hθ]
    have hc : Continuous fun x : ℝ => g (x + v * I) := continuous_iff_continuousAt.mpr fun x => by
      have h1 : ContinuousAt g ((x : ℂ) + v * I) := (gd _ (by simpa using ha)).continuousAt
      exact h1.comp (f := fun x : ℝ => (x : ℂ) + v * I) (by fun_prop)
    refine (integrable_norm_iff hc.aestronglyMeasurable).mp ?_
    simp only [gn]
    exact (hi v hv).const_mul _
  have move (v : ℝ) (hv : v ∈ ({θ, -θ} : Set ℝ)) (hu : u * v = -θ * |u|) :
      ‖∫ x : ℝ, g x‖ ≤ Real.exp (-θ * |u|) * ∫ x : ℝ, Real.exp (η * x) * ‖f (x + v * I)‖ := by
    have ha : |v| = θ := by
      rcases hv with rfl | rfl
      · exact abs_of_pos hθ
      · rw [abs_neg, abs_of_pos hθ]
    have hs := line_shift (g := g) (v := v) (fun z hz => gd z (hz.trans ha.le)) (by
      intro ε he
      obtain ⟨T, hT⟩ := h0 (ε / Real.exp (|u| * θ)) (by positivity)
      refine ⟨T, fun z hz ht => ?_⟩
      have h1 := hT z (hz.trans ha.le) ht
      rw [le_div_iff₀ (Real.exp_pos _)] at h1
      have h2 : ‖g z‖ = Real.exp (u * z.im) * (Real.exp (η * z.re) * ‖f z‖) := by
        simpa only [Complex.re_add_im] using gn z.re z.im
      rw [h2, mul_comm]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) h1
      calc u * z.im ≤ |u * z.im| := le_abs_self _
        _ = |u| * |z.im| := abs_mul _ _
        _ ≤ |u| * θ := mul_le_mul_of_nonneg_left (hz.trans ha.le) (abs_nonneg _))
      (by simpa using gi 0 (by simp)) (gi v (by rcases hv with rfl | rfl <;> simp))
    rw [hs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [gn, hu]
    exact integral_const_mul _ _
  rcases le_total 0 u with h | h
  · refine (move (-θ) (by simp) (by rw [abs_of_nonneg h]; ring)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
  · refine (move θ (by simp) (by rw [abs_of_nonpos h]; ring)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le

lemma exp_abs : ∫ x : ℝ, Real.exp (-|x|) = 2 := by
  rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero, mul_one]

/-- The bound for functions with exponential decay on the strip. -/
theorem horizontal {f : ℂ → ℂ} {θ η β : ℝ} (hθ : 0 < θ)
    (hd : ∀ z : ℂ, |z.im| ≤ θ → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, |z.im| ≤ θ → Real.exp (η * z.re) * ‖f z‖ ≤ β * Real.exp (-|z.re|)) (u : ℝ) :
    ‖∫ x : ℝ, Complex.exp (-I * (u + η * I) * x) * f x‖ ≤ 2 * β * Real.exp (-θ * |u|) := by
  have hβ : 0 ≤ β := by
    have h := hb 0 (by simpa using hθ.le)
    simp only [Complex.zero_re, mul_zero, Real.exp_zero, one_mul, abs_zero, neg_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hE : Integrable fun x : ℝ => Real.exp (-|x|) :=
    Integrable.of_integral_ne_zero (by rw [exp_abs]; norm_num)
  have line (v : ℝ) (hv : |v| ≤ θ) (x : ℝ) :
      Real.exp (η * x) * ‖f (x + v * I)‖ ≤ β * Real.exp (-|x|) := by
    simpa using hb (x + v * I) (by simpa using hv)
  have int (v : ℝ) (hv : |v| ≤ θ) : Integrable fun x : ℝ => Real.exp (η * x) * ‖f (x + v * I)‖ := by
    have hc : Continuous fun x : ℝ => f (x + v * I) := continuous_iff_continuousAt.mpr fun x => by
      have h1 : ContinuousAt f ((x : ℂ) + v * I) := (hd _ (by simpa using hv)).continuousAt
      exact h1.comp (f := fun x : ℝ => (x : ℂ) + v * I) (by fun_prop)
    have hc' : Continuous fun x : ℝ => Real.exp (η * x) * ‖f (x + v * I)‖ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc.norm
    refine (hE.const_mul β).mono' hc'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact line v hv x
  have val (v : ℝ) (hv : |v| ≤ θ) : ∫ x : ℝ, Real.exp (η * x) * ‖f (x + v * I)‖ ≤ 2 * β := by
    refine (integral_mono (int v hv) (hE.const_mul β) (line v hv)).trans_eq ?_
    rw [integral_const_mul, exp_abs, mul_comm]
  have a₁ : |θ| ≤ θ := (abs_of_pos hθ).le
  have a₂ : |(-θ)| ≤ θ := by rw [abs_neg]; exact a₁
  refine (shift_bound hθ hd (fun ε he => ?_) (fun v hv => int v ?_) u).trans ?_
  · refine ⟨-Real.log (ε / (β + 1)), fun z hz ht => (hb z hz).trans ?_⟩
    have h1 : Real.exp (-|z.re|) ≤ ε / (β + 1) := by
      rw [← Real.exp_log (show 0 < ε / (β + 1) by positivity)]
      exact Real.exp_le_exp.mpr (by linarith)
    calc β * Real.exp (-|z.re|) ≤ β * (ε / (β + 1)) := mul_le_mul_of_nonneg_left h1 hβ
      _ ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  · rcases hv with rfl | rfl | rfl
    · simpa using hθ.le
    · exact a₁
    · exact a₂
  · rw [mul_comm (2 * β)]
    exact mul_le_mul_of_nonneg_left (max_le (val θ a₁) (val (-θ) a₂)) (Real.exp_pos _).le

/-- The largest value of the weight times the exponential decay. -/
theorem weight_loss {θ : ℝ} (hθ : 0 < θ) :
    IsGreatest (range fun u : ℝ => Real.exp (2 * √(π * |u|)) * Real.exp (-θ * |u|))
      (Real.exp (π / θ)) := by
  have key (a : ℝ) (ha : 0 ≤ a) : 2 * √(π * a) - θ * a = π / θ - (√π - θ * √a) ^ 2 / θ := by
    have h1 := Real.sq_sqrt Real.pi_pos.le
    have h2 := Real.sq_sqrt ha
    rw [Real.sqrt_mul Real.pi_pos.le]
    field_simp
    linear_combination h1 + θ ^ 2 * h2
  constructor
  · refine ⟨π / θ ^ 2, ?_⟩
    have hp : 0 ≤ π / θ ^ 2 := by positivity
    have hs : √(π / θ ^ 2) = √π / θ := by rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hθ.le]
    simp only
    rw [← Real.exp_add, abs_of_nonneg hp, neg_mul, ← sub_eq_add_neg, key _ hp, hs,
      mul_div_cancel₀ _ hθ.ne']
    simp
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [← Real.exp_add, neg_mul, ← sub_eq_add_neg, key _ (abs_nonneg u)]
    exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

/-- The value of the loss for the angle used in the paper. -/
theorem loss_value {κ : ℝ} (hκ : 1 < κ) :
    Real.exp (π / (π / (κ + 10 * Real.log κ + 4))) = Real.exp 4 * κ ^ 10 * Real.exp κ := by
  have h0 : 0 < κ := by linarith
  have hl := Real.log_pos hκ
  rw [div_div_cancel₀ Real.pi_pos.ne', show κ + 10 * Real.log κ + 4 = 4 + (10:ℕ) * Real.log κ + κ by
    push_cast; ring, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log h0]

#print axioms shift_bound
#print axioms horizontal
#print axioms weight_loss
#print axioms loss_value
end Journal
