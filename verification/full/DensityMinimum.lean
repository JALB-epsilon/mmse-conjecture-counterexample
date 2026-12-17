import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
A direct minimization of the Gaussian squared loss.
This file imports Mathlib alone. All Borel decoders participate, even ones
of infinite loss. The proof uses Tonelli and a quadratic in the decoder value.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real ENNReal
namespace DensityAudit

def attainable (μ : Measure ℝ) (s : ℝ) : Set ℝ≥0∞ :=
  {v | ∃ g : ℝ → ℝ, Measurable g ∧
    v = ∫⁻ w : ℝ × ℝ, ENNReal.ofReal ((w.1 - g (√s * w.1 + w.2))^2)
      ∂(μ.prod (gaussianReal 0 1))}

/-- A discrepancy on a half-line suffices to distinguish the distributions. -/
def witness : Prop :=
  ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun x : ℝ => x) μ ∧ Integrable (fun x : ℝ => x) ν ∧
    Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
    (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
    (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
    (∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0) ∧
    (∀ b e : ℝ, e = 1 ∨ e = -1 → ∃ c : ℝ,
      ν (Iic c) ≠ μ {x | b + e*x ≤ c}) ∧
    ∀ s : ℝ, 0 ≤ s → ∃ v : ℝ≥0∞, 0 < v ∧ v ≤ 1 ∧ (s = 0 → v = 1) ∧
      IsLeast (attainable μ s) v ∧ IsLeast (attainable ν s) v

def k (s x y : ℝ) := gaussianPDFReal (√s*x) 1 y

def a (μ : Measure ℝ) (s y : ℝ) :=
  (∫ x, k s x y*x ∂μ) / (∫ x, k s x y ∂μ)

def q (μ : Measure ℝ) (s y v : ℝ) := ∫ x, k s x y*(x-v)^2 ∂μ

def optimum (μ : Measure ℝ) (s : ℝ) := ∫ y, q μ s y (a μ s y)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable (h2 : Integrable (fun x : ℝ => x^2) μ)

lemma kpos (s x y : ℝ) : 0 < k s x y := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma mkernel (s : ℝ) : Measurable (fun p : ℝ × ℝ => k s p.1 p.2) := by
  simp only [k, gaussianPDFReal]
  fun_prop

omit [IsProbabilityMeasure μ] in
lemma weighted {f : ℝ → ℝ} (hf : Integrable f μ) (s y : ℝ) :
    Integrable (fun x => k s x y * f x) μ := by
  have hm : Measurable (fun x => k s x y) :=
    by unfold k gaussianPDFReal; fun_prop
  apply hf.bdd_mul (c := (√(2*π))⁻¹) hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (kpos s x y)]
  simp only [k, gaussianPDFReal, NNReal.coe_one, mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y - √s*x)]))

omit [IsProbabilityMeasure μ] in
include h2 in
lemma square :
    MemLp (fun x : ℝ => x) 2 μ :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2

include h2 in
lemma qint (s y v : ℝ) : Integrable (fun x => k s x y * (x-v)^2) μ :=
  weighted ((square h2).sub (memLp_const v)).integrable_sq s y

include h2 in
lemma best (s y v : ℝ) : q μ s y (a μ s y) ≤ q μ s y v := by
  have hk : Integrable (fun x => k s x y) μ := by
    simpa using weighted (integrable_const (μ:=μ) (1:ℝ)) s y
  have hd : 0 < ∫ x, k s x y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (kpos s x y).le) hk).mpr
    rw [show Function.support (fun x => k s x y) = univ from
      eq_univ_of_forall (fun x => (kpos s x y).ne'), measure_univ]
    exact one_pos
  have h1 := weighted ((square h2).integrable (by norm_num)) s y
  have expand (r : ℝ) : q μ s y r =
      (∫ x, k s x y * x^2 ∂μ) - (∫ x, k s x y*x ∂μ)*(2*r)
        + (∫ x, k s x y ∂μ)*r^2 := by
    have hs := weighted h2 s y
    unfold q
    rw [show (fun x => k s x y * (x-r)^2) =
      fun x => k s x y * x^2 - k s x y * x * (2*r) + k s x y * r^2 by
        funext x; ring]
    erw [integral_add (hs.sub (h1.mul_const (2*r))) (hk.mul_const (r^2)),
        integral_sub hs (h1.mul_const _), integral_mul_const, integral_mul_const]
  have he : q μ s y v - q μ s y (a μ s y) =
      (∫ x, k s x y ∂μ) * (v - a μ s y)^2 := by
    rw [expand, expand, a]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg hd.le (sq_nonneg _)

lemma adec (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) : Measurable (a μ s) := by
  have hk := mkernel s
  exact ((hk.mul measurable_fst).stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable.div
    (hk.stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable

/- Evaluate even an infinite risk by a nonnegative integral in the observation. -/
include h2 in
lemma evaluate (s : ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫⁻ w : ℝ × ℝ, ENNReal.ofReal ((w.1 - g (√s * w.1 + w.2))^2)
      ∂(μ.prod (gaussianReal 0 1))) =
    ∫⁻ y : ℝ, ENNReal.ofReal (q μ s y (g y)) := by
  let L := fun x y : ℝ => ENNReal.ofReal (k s x y * (x-g y)^2)
  have ml : Measurable (Function.uncurry L) :=
    ((mkernel s).mul ((measurable_fst.sub (hg.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  rw [lintegral_prod _ (by fun_prop)]
  calc
    _ = ∫⁻ x, ∫⁻ y, L x y ∂volume ∂μ := by
      apply lintegral_congr
      intro x
      let f := fun y : ℝ => ENNReal.ofReal ((x-g y)^2)
      have mf : Measurable f := by unfold f; fun_prop
      change (∫⁻ z, f (√s*x + z) ∂(gaussianReal 0 1)) = _
      rw [← lintegral_map (g:=fun z => √s*x + z) mf (by fun_prop),
        gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) mf]
      apply lintegral_congr
      intro y
      dsimp only [L]
      rw [ENNReal.ofReal_mul (kpos s x y).le]
      rfl
    _ = ∫⁻ y, ∫⁻ x, L x y ∂μ ∂volume := lintegral_lintegral_swap ml.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      exact (ofReal_integral_eq_lintegral_ofReal (qint h2 s y (g y))
        (ae_of_all _ fun x => mul_nonneg (kpos s x y).le (sq_nonneg _))).symm

include h2 in
theorem least (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = 1) (s : ℝ) :
    0 < ENNReal.ofReal (optimum μ s) ∧ ENNReal.ofReal (optimum μ s) ≤ 1 ∧
    (s = 0 → ENNReal.ofReal (optimum μ s) = 1) ∧
    IsLeast (attainable μ s) (ENNReal.ofReal (optimum μ s)) := by
  let R := fun y => q μ s y (a μ s y)
  have mr : Measurable R := by
    have mf := (mkernel s).mul ((measurable_fst.sub
      ((adec μ s).comp measurable_snd)).pow_const 2)
    exact (mf.stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable
  have nr (y : ℝ) : 0 ≤ R y :=
    integral_nonneg fun x => mul_nonneg (kpos s x y).le (sq_nonneg _)
  have z : (∫⁻ y, ENNReal.ofReal (q μ s y 0)) = 1 := by
    rw [← evaluate h2 s (fun _ => 0) measurable_const]
    simp only [sub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal (h2.comp_fst (gaussianReal 0 1))
       (ae_of_all _ fun _ => sq_nonneg _), integral_fun_fst (fun x : ℝ => x^2), hv]
    simp
  have b : (∫⁻ y, ENNReal.ofReal (R y)) ≤ 1 :=
    (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (best h2 s y 0)).trans z.le
  have nn : 0 ≤ᵐ[volume] R := ae_of_all _ nr
  have ir := (lintegral_ofReal_ne_top_iff_integrable mr.aestronglyMeasurable nn).mp
    (ne_of_lt (lt_of_le_of_lt b ENNReal.one_lt_top))
  have eq : ENNReal.ofReal (optimum μ s) = ∫⁻ y, ENNReal.ofReal (R y) :=
    ofReal_integral_eq_lintegral_ofReal ir nn
  refine ⟨ENNReal.ofReal_pos.mpr ?_, eq.trans_le b, ?_, ?_⟩
  · suffices hr : ∀ y, 0 < R y by
      apply (integral_pos_iff_support_of_nonneg nr ir).mpr
      rw [show Function.support R = univ from eq_univ_of_forall fun y => (hr y).ne']
      simp
    intro y
    apply lt_of_le_of_ne (nr y)
    intro he
    have h := (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (kpos s x y).le (sq_nonneg _)) (qint h2 s y (a μ s y))).mp he.symm
    have hc : (fun x : ℝ => x) =ᵐ[μ] (fun _ => a μ s y) := by
      filter_upwards [h] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (kpos s x y).ne'))
    have u := integral_congr_ae hc
    have w := integral_congr_ae (show (fun x : ℝ => x^2) =ᵐ[μ] (fun _ => (a μ s y)^2)
      from hc.mono fun x hx => congrArg (·^2) hx)
    simp [hm] at u
    simp [hv, ← u] at w
  · intro hz
    have ha (y : ℝ) : a μ s y = 0 := by
      simp only [a, k, hz, Real.sqrt_zero, zero_mul]
      rw [integral_const_mul _ (fun x : ℝ => x), hm, mul_zero, zero_div]
    rw [eq, ← z]
    simp only [R, ha]
  · rw [eq]
    constructor
    · exact ⟨a μ s, adec μ s, (evaluate h2 s _ (adec μ s)).symm⟩
    · rintro _ ⟨g,hg,rfl⟩
      rw [evaluate h2 s g hg]
      exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (best h2 s y (g y))

#print axioms least
end DensityAudit
