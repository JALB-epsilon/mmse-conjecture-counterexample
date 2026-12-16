import MCosine

/-! # The Gaussian cosine transform and a change of scale -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

lemma gauss_char (t : ℝ) : (∫ x, Real.cos (t*x) ∂noise) = Real.exp (-t^2/2) := by
  let g := fun x : ℝ => Complex.exp ((↑t:ℂ)*↑x*Complex.I)
  have hg : Integrable g noise := by
    apply (integrable_const (μ:=noise) (1:ℝ)).mono' (by unfold g; fun_prop)
    exact ae_of_all _ fun x => by simp [g,Complex.norm_exp]
  have ha : (fun x => Real.cos (t*x)) = fun x => Complex.reCLM (g x) := by
    ext x
    simp [g,←Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]
  have hc : (∫ x, g x ∂noise) = (↑(Real.exp (-t^2/2)):ℂ) := by
    rw [←charFun_apply_real t,charFun_gaussianReal]
    simp [Complex.ofReal_exp,neg_div]
  rw [ha]
  refine (Complex.reCLM.integral_comp_comm hg).trans ?_
  rw [hc]
  rfl

lemma gauss_cos (t : ℝ) : (∫ x, density x*Real.cos (t*x)) = Real.exp (-t^2/2) := by
  rw [←gauss_char,integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp [density,gaussianPDFReal]

lemma scaled_cos (hs : 0 < s) (b : ℝ) :
    (√s)⁻¹*density (b/√s) = (2*π)⁻¹ * ∫ t, heat s t*Real.cos (b*t) := by
  let g := fun x => density x*Real.cos (b/√s*x)
  have h : (∫ t, g (√s*t)) = (√s)⁻¹*Real.exp (-(b/√s)^2/2) := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity),smul_eq_mul]
    exact congrArg ((√s)⁻¹*·) (gauss_cos (b/√s))
  have hp : 0 < √s := by positivity
  have he (t : ℝ) : g (√s*t) = (√(2*π))⁻¹*(heat s t*Real.cos (b*t)) := by
    unfold g density heat
    rw [mul_pow,Real.sq_sqrt hs.le,←mul_assoc (b/√s),div_mul_cancel₀ _ hp.ne',neg_mul,mul_assoc]
  simp only [he,integral_const_mul] at h
  rw [density,mul_left_comm,←h,←mul_assoc,←mul_inv,←pow_two,Real.sq_sqrt (by positivity)]

lemma cos_swap (hs : 0 < s) (a r : ℝ) :
    (∫ u, profile u*(∫ t, heat s t*Real.cos (((2*u+r)/a)*t))) =
    π*∫ t, heat s t*kappa (t/a)*Real.cos (r*(t/a)) := by
  let g := fun u t => profile u*(heat s t*Real.cos (((2*u+r)/a)*t))
  have hi : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    apply (profile_int.mul_prod (heat_int hs)).mono'
    · have := profile_cont
      unfold g Function.uncurry heat
      fun_prop
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      unfold Function.uncurry g
      rw [←mul_assoc]
      exact cos_bound (mul_nonneg (profile_pos _).le (Real.exp_pos _).le) _
  have hh (u : ℝ) : profile u*(∫ t, heat s t*Real.cos (((2*u+r)/a)*t)) = ∫ t, g u t :=
    (integral_const_mul _ _).symm
  have hu (t : ℝ) : (∫ u, g u t) = π*(heat s t*kappa (t/a)*Real.cos (r*(t/a))) := by
    have ht (u : ℝ) : g u t = heat s t*(profile u*Real.cos ((2*u+r)*(t/a))) := by
      unfold g
      rw [div_mul_eq_mul_div,←mul_div_assoc,mul_left_comm]
    simp only [ht,integral_const_mul,kappa_shift]
    ring
  simp only [hh,integral_integral_swap hi,hu,integral_const_mul]


end MMSE
