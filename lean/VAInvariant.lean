import VABase
import MTransport

/-! # Congruence and moments under Gaussian smoothing -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat
open Complex (I)

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ≥0}

lemma charFun_affine (μ : Measure ℝ) (b η ξ : ℝ) :
    charFun (μ.map (fun x => b+η*x)) ξ =
      Complex.exp (ξ*b*I) * charFun μ (η*ξ) := by
  rw [charFun_apply_real,charFun_apply_real,integral_map (by fun_prop) (by fun_prop)]
  erw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (fun x => by
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring))

lemma charFun_smooth (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ≥0) (ξ : ℝ) :
    charFun (smooth μ t) ξ = charFun μ ξ * Complex.exp (-((t:ℝ):ℂ) * ξ^2 / 2) := by
  rw [smooth,charFun_conv,charFun_gaussianReal]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,neg_mul,neg_div]

/-- A translation or reflection between the smoothed laws lifts with the same
parameters to the original laws. -/
theorem map_of_smooth_map {b η : ℝ} (hη : η = 1 ∨ η = -1)
    (h : smooth ν t = (smooth μ t).map (fun x => b+η*x)) :
    ν = μ.map (fun x => b+η*x) := by
  apply Measure.ext_of_charFun
  funext ξ
  have he := congrArg (fun M => charFun M ξ) h
  dsimp only at he
  rw [charFun_smooth,charFun_affine,charFun_smooth,
    Complex.ofReal_mul,mul_pow] at he
  have hη' : (η:ℂ)^2 = 1 := by rcases hη with rfl|rfl <;> norm_num
  rw [hη',one_mul,← mul_assoc] at he
  rw [charFun_affine]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) he

theorem congruent_of_smooth (h : congruent (smooth μ t) (smooth ν t)) : congruent μ ν := by
  obtain ⟨b,η,hη,h⟩ := h
  exact ⟨b,η,hη,map_of_smooth_map hη h⟩

lemma mean_smooth (hμ : MemLp id 2 μ) (t : ℝ≥0) :
    (∫ x, x ∂smooth μ t) = ∫ x, x ∂μ := by
  have hi := (memLp_smooth hμ t).integrable (by norm_num)
  rw [smooth,Measure.conv,integrable_map_measure (by fun_prop) (by fun_prop)] at hi
  have hg : Integrable (fun x : ℝ => x) (gaussianReal 0 t) := (memLp_id_gaussianReal' (μ:=0) (v:=t) 2 (by norm_num)).integrable (by norm_num)
  rw [smooth,Measure.conv,integral_map (by fun_prop) (by fun_prop),integral_prod (fun p : ℝ×ℝ => p.1+p.2) hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_add (integrable_const _) hg,integral_id_gaussianReal]
  simp

lemma centered_smooth (hμ : Integrable (fun x : ℝ => x^2) μ)
    (h : (∫ x, x ∂μ) = 0) (t : ℝ≥0) :
    (∫ x, x ∂smooth μ t) = 0 := by
  rw [mean_smooth ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hμ),h]

lemma gaussian_second (t : ℝ≥0) :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 t) = (t:ℝ) := by
  have he := variance_fun_id_gaussianReal (μ:=0) (v:=t)
  rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at he
  simpa using he

lemma second_smooth (hμ : Integrable (fun x : ℝ => x^2) μ) (t : ℝ≥0) :
    (∫ x : ℝ, x^2 ∂smooth μ t) = (∫ x : ℝ, x^2 ∂μ) + (t:ℝ) := by
  have hi := integrable_sq_smooth hμ t
  rw [smooth,Measure.conv,integrable_map_measure (by fun_prop) (by fun_prop)] at hi
  have hg := memLp_id_gaussianReal' (μ:=0) (v:=t) 2 (by norm_num)
  rw [smooth,Measure.conv,integral_map (by fun_prop) (by fun_prop),integral_prod (fun p : ℝ×ℝ => (p.1+p.2)^2) hi]
  have he (x : ℝ) : (∫ y : ℝ, (x+y)^2 ∂gaussianReal 0 t) = x^2 + (t:ℝ) := by
    have h₁ : Integrable (fun y : ℝ => 2*x*y) (gaussianReal 0 t) :=
      (hg.integrable (by norm_num)).const_mul _
    have h₂ : Integrable (fun y : ℝ => y^2) (gaussianReal 0 t) := hg.integrable_sq
    simp_rw [add_sq]
    erw [integral_add ((integrable_const (x^2)).add h₁) h₂,integral_add (integrable_const _) h₁,
      integral_const_mul (2*x),integral_id_gaussianReal,gaussian_second]
    simp
  simp only [he]
  rw [integral_add hμ (integrable_const _)]
  simp

end MMSE.Heat
