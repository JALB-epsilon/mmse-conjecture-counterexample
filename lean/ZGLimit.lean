import ZSetup

/-! # Gaussian domination at zero signal strength -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {S : Finset ℝ} {w : ℝ → ℝ} {s r : ℝ}

private lemma kernel_bound (hs : 0 ≤ s) (hs' : s ≤ 1) (x y : ℝ) :
    K s x y ≤ (√(2*π))⁻¹ * Real.exp (x^2) * Real.exp (-(1/4)*y^2) := by
  rw [K_eq,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have h : (√s*x)^2 ≤ x^2 := by
    rw [mul_pow,Real.sq_sqrt hs]
    exact mul_le_of_le_one_left (sq_nonneg _) hs'
  nlinarith [sq_nonneg (y-2*(√s*x)),sq_nonneg x]

private lemma envelope (hw : ∀ x ∈ S, 0 < w x) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ y : ℝ,
      blockRisk S w s y ≤ C * Real.exp (-(1/4)*y^2) := by
  refine ⟨∑ x ∈ S, w x * ((√(2*π))⁻¹ * Real.exp (x^2)) * x^2,fun s hs hs' y => ?_⟩
  refine (energy_min (scores_pos hw s y) 0).trans ?_
  rw [atPoint,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [scores,sub_zero,mul_right_comm (w x * _) (x^2) (Real.exp _),mul_assoc (w x) _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (kernel_bound hs hs' x y) (hw x hx).le) (sq_nonneg x)

private lemma block_continuous (hw : ∀ x ∈ S, 0 < w x) (hn : S.Nonempty) (y : ℝ) :
    Continuous (fun s => blockRisk S w s y) := by
  have h (x : ℝ) : Continuous (fun s => scores w s y x) := by
    simp only [scores,K_eq]
    fun_prop
  have hc : Continuous (fun s => center S (scores w s y)) := by
    apply Continuous.div₀
    · exact continuous_finset_sum S (fun x _ => (h x).mul continuous_const)
    · exact continuous_finset_sum S (fun x _ => h x)
    exact fun s => (Finset.sum_pos (scores_pos hw s y) hn).ne'
  apply continuous_finset_sum S
  exact fun x _ => (h x).mul ((continuous_const.sub hc).pow 2)

lemma block_limit_zero (hw : ∀ x ∈ S, 0 < w x) (hn : S.Nonempty) :
    Tendsto (blockMM S w) (𝓝[>] 0) (𝓝 (blockMM S w 0)) := by
  obtain ⟨C,hC⟩ := envelope hw
  apply tendsto_integral_filter_of_dominated_convergence
    (F:=blockRisk S w) (f:=blockRisk S w 0) (fun y => C*Real.exp (-(1/4)*y^2))
  · exact Eventually.of_forall fun s => (block_int hw s).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs hs'
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (block_nn hw _ _)]
    exact hC s (le_of_lt hs) (le_of_lt hs') y
  · exact (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/4 by norm_num)).const_mul C
  exact ae_of_all _ fun y => ((block_continuous hw hn y).tendsto 0).mono_left nhdsWithin_le_nhds

lemma finite_limit_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ.support.Finite) :
    Tendsto (mmse μ) (𝓝[>] 0) (𝓝 (mmse μ 0)) := by
  have h := hμ.coe_toFinset.symm
  have he := funext (mmse_block (finite_second hμ) h (finite_mass h))
  rw [he]
  exact block_limit_zero (finite_mass h) (support_ne h)

/-- The observation interval obtained by imposing a fixed bound on the tilt parameter. -/
def band (r s : ℝ) := (fun y : ℝ => √s*y) ⁻¹' Icc (-r) r

def insideRisk (S : Finset ℝ) (w : ℝ → ℝ) (r s : ℝ) :=
  (band r s).indicator (blockRisk S w s)

def insideMM (S : Finset ℝ) (w : ℝ → ℝ) (r s : ℝ) := ∫ y, insideRisk S w r s y

lemma band_meas (r s : ℝ) : MeasurableSet (band r s) :=
  measurableSet_Icc.preimage (by fun_prop)

lemma inside_int (hw : ∀ x ∈ S, 0 < w x) (r s : ℝ) : Integrable (insideRisk S w r s) :=
  (block_int hw s).indicator (band_meas r s)

lemma band_neg (r s y : ℝ) : -y ∈ band r s ↔ y ∈ band r s := by
  simp only [band,mem_preimage,mem_Icc,mul_neg]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith


private lemma scale_outside {y : ℝ} (hs : 0 < s) (hr : 0 < r) (hy : y ∉ band r s)
    (n : ℕ) : (r^2)^n ≤ (y^2)^n * s^n := by
  have h : r ≤ |√s*y| := le_of_not_gt fun h => hy (abs_le.mp h.le)
  have hh := pow_le_pow_left₀ hr.le h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hs.le,mul_comm] at hh
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hh _

private lemma bound_complement (hw : ∀ x ∈ S, 0 < w x) (hs : 0 < s) (hr : 0 < r)
    {C y : ℝ} (hC : blockRisk S w s y ≤ C * Real.exp (-(1/4)*y^2)) (n : ℕ) :
    ‖(blockRisk S w s y - insideRisk S w r s y)/s^n‖ ≤
      C * (y^(2*n)*Real.exp (-(1/4)*y^2))/(r^2)^n := by
  have hp := block_nn hw s y
  rw [pow_mul,mul_left_comm C,insideRisk]
  by_cases hy : y ∈ band r s
  · rw [indicator_of_mem hy,sub_self,zero_div,norm_zero]
    exact div_nonneg (mul_nonneg (by positivity) (hp.trans hC)) (by positivity)
  rw [indicator_of_notMem hy,sub_zero,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hp (by positivity)),
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((y^2)^n),mul_assoc]
  exact mul_le_mul hC (scale_outside hs hr hy n) (by positivity) (hp.trans hC)

theorem negligible_complement (hw : ∀ x ∈ S, 0 < w x) (hr : 0 < r) (n : ℕ) :
    Tendsto (fun s => (blockMM S w s - insideMM S w r s)/s^n) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := envelope hw
  let F (s y : ℝ) := (blockRisk S w s y - insideRisk S w r s y)/s^n
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s =>
      (((block_int hw s).sub (inside_int hw r s)).div_const _).aestronglyMeasurable
  have hu : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᵐ y : ℝ,
      ‖F s y‖ ≤ C * (y^(2*n)*Real.exp (-(1/4)*y^2))/(r^2)^n := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s hs hs'
    exact ae_of_all _ fun y => bound_complement hw hs hr (hC s (le_of_lt hs) (le_of_lt hs') y) n
  have hi := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
    (s:=↑(2*n)) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*n)])
  simp only [Real.rpow_natCast] at hi
  have hl : ∀ᵐ y : ℝ, Tendsto (fun s => F s y) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards with y
    have ht : Tendsto (fun s : ℝ => √s*y) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((Real.continuous_sqrt.tendsto 0).mul_const y).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)] with s hs
    have hy : y ∈ band r s := hs
    dsimp only [F]
    rw [insideRisk,indicator_of_mem hy,sub_self,zero_div]
  have hd := tendsto_integral_filter_of_dominated_convergence (f:=fun _ => 0)
    _ hm hu ((hi.const_mul C).div_const _) hl
  rw [integral_zero] at hd
  refine hd.congr fun s => ?_
  rw [show (∫ y, F s y) = (∫ y, blockRisk S w s y - insideRisk S w r s y)/s^n from
    integral_div _ _,integral_sub (block_int hw s) (inside_int hw r s)]
  rfl

end Low

end MMSE
