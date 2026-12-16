import MCanonical

/-! # A lower bound from two neighborhoods in the support -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def win (x δ : ℝ) := Ioo (x-δ) (x+δ)

lemma win_mass (hx : x ∈ μ.support) (hδ : 0 < δ) : 0 < μ.real (win x δ) := by
  have hp := (Measure.mem_support_iff_forall x).mp hx (win x δ)
    (Ioo_mem_nhds (by linarith) (by linarith))
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

omit [IsProbabilityMeasure μ] in
lemma on_set (hf : Integrable f μ) (hh : ∀ x, 0 ≤ f x)
    (hs : MeasurableSet S) (hm : μ S ≠ ∞) (hb : ∀ x ∈ S, c ≤ f x) :
    μ.real S*c ≤ ∫ x, f x ∂μ := by
  rw [←smul_eq_mul,←integral_indicator_const c hs]
  apply integral_mono ((integrable_indicator_iff hs).mpr (integrableOn_const hm)) hf
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact hb _ hx
  rw [indicator_of_notMem hx]
  exact hh _

def floorK (R s : ℝ) := (√(2*π))⁻¹*Real.exp (-s*(R^2/2))

lemma floor_pos (R s : ℝ) : 0 < floorK R s := by unfold floorK; positivity

lemma K_lower (hs : 0 ≤ s) (hx : |x-u| ≤ h+δ) (hy : y ∈ win (√s*u) 1)
    (ht : 1 ≤ √s*δ) :
    floorK (h+2*δ) s ≤ K s x y := by
  unfold win at hy
  have hy' : |y-√s*u| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h1 : |y-√s*x| ≤ √s*(h+2*δ) := by
    rw [show y-√s*x = y-√s*u - √s*(x-u) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg s)]
    linarith [mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg s)]
  have h2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  rw [mul_pow,Real.sq_sqrt hs] at h2
  rw [K_eq,floorK]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

lemma cost_bound (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 ≤ s)
    (hδ : 0 < δ) (hy : y ∈ win (√s*u) 1) (ht : 1 ≤ √s*δ)
    (hx : ∀ t ∈ win x δ, |t-u| ≤ h+δ ∧ δ ≤ |t-v|) :
    μ.real (win x δ)*(floorK (h+2*δ) s * δ^2) ≤ cost μ s y v := by
  apply on_set (cost_int hi s y v) (fun t => mul_nonneg (K_pos _ _ _).le (sq_nonneg _))
    measurableSet_Ioo (measure_ne_top _ _)
  intro t ht'
  have h1 := (hx t ht').1
  have h2 := (hx t ht').2
  apply mul_le_mul (K_lower hs h1 hy ht) _ (sq_nonneg _) (K_pos _ _ _).le
  simpa only [sq_abs] using pow_le_pow_left₀ hδ.le h2 2

lemma risk_bound (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 ≤ s)
    (hδ : 0 < δ) (hh : 2*δ ≤ h) (hy : y ∈ win (√s*u) 1) (ht : 1 ≤ √s*δ) :
    min (μ.real (win (u-h) δ)) (μ.real (win (u+h) δ))*(floorK (h+2*δ) s * δ^2) ≤
      risk μ s y := by
  have hn := mul_nonneg (floor_pos (h+2*δ) s).le (sq_nonneg δ)
  rcases le_total u (average μ s y) with hl|hl
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
      (cost_bound hi hs hδ hy ht ?_)
    intro t h1
    obtain ⟨h2,h3⟩ := h1
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,le_trans (by linarith) (neg_le_abs _)⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans
    (cost_bound hi hs hδ hy ht ?_)
  intro t h1
  obtain ⟨h2,h3⟩ := h1
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,le_trans (by linarith) (le_abs_self _)⟩


end MMSE
