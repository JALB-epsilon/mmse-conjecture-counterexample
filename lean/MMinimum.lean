import MSeparated

/-! # Pointwise minimization and a weighted integrated upper bound -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

lemma complete_square (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) :
    cost μ s y v = risk μ s y + (∫ x, K s x y ∂μ)*(average μ s y-v)^2 := by
  let u := average μ s y
  have h1 : Integrable (fun x => K s x y*(x-u)) μ :=
    kernel_product (((second hi).integrable (by norm_num)).sub (integrable_const u)) s y
  have he : (fun x => K s x y*(x-v)^2) = fun x =>
      K s x y*(x-u)^2 + K s x y*(x-u)*(2*(u-v)) + K s x y*(u-v)^2 := by
    ext x
    ring
  have h2 : Integrable (fun x => K s x y*(x-u)^2 + K s x y*(x-u)*(2*(u-v))) μ :=
    (cost_int hi s y u).add (h1.mul_const _)
  rw [cost,he,integral_add h2 ((kernel_sum μ _ _).1.mul_const _),
    integral_add (cost_int hi _ _ _) (h1.mul_const _),integral_mul_const,
    (posterior hi s y u).mpr rfl,zero_mul,add_zero,integral_mul_const]
  rfl

lemma minimum (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) : risk μ s y ≤ cost μ s y v := by
  rw [complete_square hi s y v]
  exact le_add_of_nonneg_right (mul_nonneg (kernel_sum μ s y).2.le (sq_nonneg _))

lemma upper_integral (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ)
    {U : ℝ × ℝ → ℝ} (hj : Integrable U (μ.prod volume))
    (hu : ∀ y, ∃ v, ∀ x ∈ μ.support, K s x y*(x-v)^2 ≤ U (x,y)) :
    mmse μ s ≤ ∫ z, U z ∂μ.prod volume := by
  rw [mmse,integral_prod_symm _ hj]
  apply integral_mono_ae (risk_int hi s) hj.integral_prod_right
  filter_upwards [hj.prod_left_ae] with y hy
  obtain ⟨v,hv⟩ := hu y
  exact (minimum hi s y v).trans (integral_mono_ae (cost_int hi _ _ _) hy
    (by filter_upwards [Measure.support_mem_ae (μ:=μ)] with x hx using hv x hx))


end MMSE
