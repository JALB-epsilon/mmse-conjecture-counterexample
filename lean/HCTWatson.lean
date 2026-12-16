import HCTScale

/-! # Sharp Laplace asymptotics from the first active germ -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace High

namespace Watson

variable {r : ℝ → ℝ} {s₀ s : ℝ}

private lemma weight_shift (s₀ s u : ℝ) :
    Real.exp (-s*u) * r u =
      Real.exp (-(s-s₀)*u) * (Real.exp (-s₀*u) * r u) := by
  rw [← mul_assoc, ← Real.exp_add, show -(s-s₀)*u + -s₀*u = -s*u by ring]

private lemma later_integrable (hInt : Integrable (fun u : ℝ => Real.exp (-s₀*u) * r u))
    (hNeg : ∀ u < 0, r u = 0) (hs : s₀ ≤ s) :
    Integrable (fun u : ℝ => Real.exp (-s*u) * r u) := by
  have hc : Continuous (fun u : ℝ => Real.exp (-(s-s₀)*u)) := by fun_prop
  rw [funext (weight_shift (r := r) s₀ s)]
  refine hInt.norm.mono' (hc.aestronglyMeasurable.mul hInt.aestronglyMeasurable) ?_
  filter_upwards with u
  rcases lt_or_ge u 0 with h | h
  · simp [hNeg u h]
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hs)) h

private lemma tail_bound (hInt : Integrable (fun u : ℝ => Real.exp (-s₀*u) * r u))
    (hs : s₀ ≤ s) (T : ℝ) :
    ‖∫ u in Ici T, Real.exp (-s*u) * r u‖ ≤
      Real.exp (-(s-s₀)*T) * ∫ u : ℝ, ‖Real.exp (-s₀*u) * r u‖ := by
  rw [← integral_indicator measurableSet_Ici, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hInt.norm.const_mul _) (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ Ici T
  · rw [indicator_of_mem hu, weight_shift s₀, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr (sub_nonneg.mpr hs)))) (norm_nonneg _)
  rw [indicator_of_notMem hu, norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

private lemma tail_limit (L : Leading r)
    (hInt : Integrable (fun u : ℝ => Real.exp (-s₀*u) * r u)) :
    Tendsto (fun s : ℝ => (√s)^L.j * Real.exp (s*L.H) *
      (√s * ∫ u in Ici (L.H+L.d^2), Real.exp (-s*u) * r u)) atTop (𝓝 0) := by
  let T := L.H+L.d^2
  let C := ∫ u : ℝ, ‖Real.exp (-s₀*u) * r u‖
  have ht := (sqrt_power_decay (L.j+1) (pow_pos L.pos 2)).mul_const (Real.exp (s₀*T) * C)
  rw [zero_mul] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [eventually_ge_atTop s₀] with s hs
  have he : Real.exp (s*L.H) * Real.exp (-(s-s₀)*T) =
      Real.exp (-(L.d^2)*s) * Real.exp (s₀*T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold T
    ring
  rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_bound hInt hs T) (Real.sqrt_nonneg _))
    (by positivity : 0 ≤ (√s)^L.j * Real.exp (s*L.H))).trans_eq ?_
  change (√s)^L.j * Real.exp (s*L.H) * (√s * (Real.exp (-(s-s₀)*T) * C)) = _
  calc
    _ = (√s)^(L.j+1) * (Real.exp (s*L.H) * Real.exp (-(s-s₀)*T)) * C := by rw [pow_succ]; ring
    _ = _ := by rw [he]; ring

lemma Leading.sharp (L : Leading r)
    (hInt : Integrable (fun u : ℝ => Real.exp (-s₀*u) * r u)) (hNeg : ∀ u < 0, r u = 0)
    {f : ℝ → ℝ} (hrepr : ∀ᶠ s : ℝ in atTop, f s =
      √s * ∫ u : ℝ, Real.exp (-s*u) * r u) :
    Tendsto (fun s : ℝ => (√s)^L.j * Real.exp (s*L.H) * f s) atTop
      (𝓝 (Real.Gamma (((L.j : ℝ)+1)/2) * L.k 0)) := by
  have ht := L.local_limit.add (tail_limit L hInt)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop s₀, hrepr] with s hs he
  have heq := integral_add_compl (measurableSet_Iio (a := L.H+L.d^2))
    (later_integrable hInt hNeg hs)
  rw [compl_Iio] at heq
  rw [he, ← heq, mul_add, mul_add]

end Watson

/-- A weighted integrable density with analytic right germs in square-root coordinates
has a sharp leading term whenever it is nonzero on a set of positive measure. -/
theorem laplace_alternative {f r : ℝ → ℝ} {s₀ : ℝ}
    (hInt : Integrable (fun u : ℝ => Real.exp (-s₀*u) * r u))
    (hNeg : ∀ u < 0, r u = 0)
    (hlocal : ∀ a : ℝ, 0 ≤ a → ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, t * r (a+t^2) = g t)
    (hrepr : ∀ᶠ s : ℝ in atTop, f s = √s * ∫ u : ℝ, Real.exp (-s*u) * r u) :
    (∀ᶠ s : ℝ in atTop, f s = 0) ∨ ∃ H : ℝ, 0 ≤ H ∧ ∃ j : ℕ, ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun s : ℝ => (√s)^j * Real.exp (s*H) * f s) atTop (𝓝 c) := by
  by_cases h : ∀ᵐ u : ℝ, r u = 0
  · left
    filter_upwards [hrepr] with s hs
    have he : (fun u : ℝ => Real.exp (-s*u) * r u) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [h] with u hu
      rw [hu, mul_zero]
    rw [hs, integral_congr_ae he, integral_zero, mul_zero]
  obtain ⟨L⟩ := Watson.nonempty_leading hNeg hlocal h
  exact Or.inr ⟨L.H, L.nonneg, L.j, _,
    mul_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne' L.ne, L.sharp hInt hNeg hrepr⟩

end High

end MMSE
