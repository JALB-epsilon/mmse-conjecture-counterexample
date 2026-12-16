import VESetup

/-! # Moment and measurability bounds in the standardized channel -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Heat.Information
open Conditioning

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s S : ℝ}

def peak : ℝ := (√(2*π))⁻¹

lemma peak_pos : 0 < peak := by unfold peak; positivity

lemma marginal_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (s y : ℝ) :
    0 < marginal μ s y := (kernel_sum μ s y).2

lemma marginal_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (s y : ℝ) :
    marginal μ s y ≤ peak := by
  exact (integral_mono (kernel_sum μ s y).1 (integrable_const peak)
    (fun x => K_le s x y)).trans_eq (by simp)

lemma marginal_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (Function.uncurry (marginal μ)) := by
  apply continuous_of_dominated (F:=fun q : ℝ × ℝ => fun a => K q.1 a q.2)
    (bound:=fun _ => peak) (fun q => (kernel_sum μ _ _).1.aestronglyMeasurable)
  · exact fun q => ae_of_all _ fun a => by
      rw [Real.norm_eq_abs,abs_of_pos (K_pos _ _ _)]
      exact K_le _ _ _
  · exact integrable_const _
  · filter_upwards with a
    simp only [K_eq]
    fun_prop

lemma logLoss_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ × ℝ) :
    Continuous (fun s => logLoss μ s p) := by
  have hc : Continuous (fun s => marginal μ s (√s*p.1+p.2)) :=
    (marginal_cont μ).comp (f:=fun s => (s,√s*p.1+p.2)) (by fun_prop)
  exact (hc.log fun s => (marginal_pos μ s _).ne').neg

lemma logLoss_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Measurable (logLoss μ s) := by
  have hc : Continuous (fun p : ℝ × ℝ => marginal μ s (√s*p.1+p.2)) :=
    (marginal_cont μ).comp (f:=fun p : ℝ × ℝ => (s,√s*p.1+p.2)) (by fun_prop)
  exact hc.measurable.log.neg

lemma slope_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Measurable (slope μ s) := by
  have hc : Measurable (fun y => marginal μ s y) :=
    (marginal_cont μ).measurable.comp (f:=fun y => (s,y)) (by fun_prop)
  let f (p : ℝ × ℝ) (a : ℝ) := K s a p.2 * ((p.2-√s*a)*(p.1-a))
  have hf : StronglyMeasurable (Function.uncurry f) := by
    simp only [f,K_eq]; fun_prop
  have hd : Measurable (fun p : ℝ × ℝ => direction μ s p.1 p.2) :=
    (hf.integral_prod_right (ν:=μ)).measurable
  exact hd.div (measurable_const.mul (hc.comp measurable_snd))

lemma kernel_deriv_bound (s a y : ℝ) : K s a y * |y-√s*a| ≤ peak := by
  let d := y-√s*a
  have hb : |d| ≤ Real.exp (d^2/2) :=
    (show |d| ≤ d^2/2+1 by linarith [sq_abs d,sq_nonneg (|d|-1)]).trans
      (Real.add_one_le_exp _)
  rw [K_eq,neg_div,Real.exp_neg,mul_assoc]
  exact mul_le_of_le_one_right peak_pos.le ((inv_mul_le_iff₀ (Real.exp_pos _)).mpr
    (by rw [mul_one]; exact hb))

lemma direction_bound (s a x y : ℝ) :
    ‖K s a y * ((y-√s*a)*(x-a))‖ ≤ peak * |x-a| := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (K_pos _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernel_deriv_bound s a y) (abs_nonneg _)

lemma distance_int (hi : Integrable (fun x : ℝ => x^2) μ) (x : ℝ) :
    Integrable (fun a => |x-a|) μ :=
  ((integrable_const x).sub ((second hi).integrable (by norm_num))).abs

lemma direction_int (hi : Integrable (fun x : ℝ => x^2) μ) (s x y : ℝ) :
    Integrable (fun a => K s a y * ((y-√s*a)*(x-a))) μ := by
  refine ((distance_int hi x).const_mul peak).mono' ?_ (ae_of_all _ fun a =>
    direction_bound s a x y)
  simp only [K_eq]; fun_prop

/-- The expected squared residual with an independent trial input. -/
def energy (μ : Measure ℝ) (s : ℝ) (p : ℝ × ℝ) :=
  ∫ a, residual s p a ^ 2 ∂μ

def cap (μ : Measure ℝ) (S : ℝ) (p : ℝ × ℝ) :=
  4*S*(p.1^2 + ∫ a, a^2 ∂μ) + 2*p.2^2

lemma residual_bound (hs : (√s)^2 ≤ S) (p : ℝ × ℝ) (a : ℝ) :
    residual s p a ^ 2 ≤ 4*S*(p.1^2+a^2)+2*p.2^2 := by
  rw [residual,show √s*p.1+p.2-√s*a = √s*(p.1-a)+p.2 by ring]
  calc
    _ ≤ 2*(√s*(p.1-a))^2 + 2*p.2^2 := by linarith [sq_nonneg (√s*(p.1-a)-p.2)]
    _ ≤ _ := by
      rw [mul_pow]
      have hi : (p.1-a)^2 ≤ 2*(p.1^2+a^2) := by linarith [sq_nonneg (p.1+a)]
      linarith [mul_le_mul hs hi (sq_nonneg _) ((sq_nonneg _).trans hs)]

lemma residual_int (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) (p : ℝ × ℝ) :
    Integrable (fun a => residual s p a ^ 2) μ := by
  refine ((((integrable_const (p.1^2)).add hi).const_mul (4*(√s)^2)).add
    (integrable_const (2*p.2^2))).mono' (by unfold residual; fun_prop) ?_
  filter_upwards with a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact residual_bound le_rfl p a

lemma energy_nonneg (μ : Measure ℝ) (s : ℝ) (p : ℝ × ℝ) : 0 ≤ energy μ s p :=
  integral_nonneg fun _ => sq_nonneg _

lemma energy_le (hi : Integrable (fun x : ℝ => x^2) μ) (hs : (√s)^2 ≤ S) (p : ℝ × ℝ) :
    energy μ s p ≤ cap μ S p := by
  have hj := (integrable_const (p.1^2)).add hi
  refine (integral_mono (residual_int hi s p) ((hj.const_mul (4*S)).add
    (integrable_const (2*p.2^2))) (residual_bound hs p)).trans_eq ?_
  erw [integral_add (hj.const_mul _) (integrable_const _),integral_const_mul,
    integral_add (integrable_const _) hi]
  simp [cap]

lemma noise_sq_int (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun p : ℝ × ℝ => p.2^2) (μ.prod noise) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq.comp_snd μ

lemma cap_int (hi : Integrable (fun x : ℝ => x^2) μ) (S : ℝ) :
    Integrable (cap μ S) (μ.prod noise) :=
  (((hi.comp_fst noise).add (integrable_const _)).const_mul _).add ((noise_sq_int μ).const_mul _)

end MMSE.Heat.Information
