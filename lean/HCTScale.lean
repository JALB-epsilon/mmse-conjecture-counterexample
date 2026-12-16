import HCTFirst
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Gaussian scaling of a leading half-power term -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace High

private lemma scale_gaussian (j : ℕ) (k : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    (√s)^(j+1) * (∫ t : ℝ in Ioi 0, Real.exp (-s*t^2) * (t^j * k t)) =
      ∫ x : ℝ in Ioi 0, x^j * Real.exp (-x^2) * k (x / √s) := by
  let F (t : ℝ) := Real.exp (-s*t^2) * (t^j * k t)
  have hscale : (∫ x : ℝ in Ioi 0, F (x / √s)) = √s * ∫ x : ℝ in Ioi 0, F x := by
    simpa only [div_eq_mul_inv, zero_mul, inv_inv, smul_eq_mul] using
      integral_comp_mul_right_Ioi F 0 (inv_pos.mpr (Real.sqrt_pos.mpr hs))
  change (√s)^(j+1) * (∫ t : ℝ in Ioi 0, F t) = _
  rw [pow_succ, mul_assoc, ← hscale, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x _
  have he : -s * (x / √s)^2 = -x^2 := by
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp
  have hp : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  dsimp only [F]
  rw [he, div_pow]
  field_simp

/-- Scaling at the origin extracts the first coefficient with its exact Gaussian factor. -/
lemma gaussian_watson (j : ℕ) {k : ℝ → ℝ} (hk : Measurable k)
    (hc : ContinuousAt k 0) (hb : ∃ C : ℝ, ∀ x, ‖k x‖ ≤ C) :
    Tendsto (fun s : ℝ =>
      (√s)^(j+1) * (∫ t : ℝ in Ioi 0, Real.exp (-s*t^2) * (t^j * k t)))
      atTop (𝓝 ((1/2 * Real.Gamma (((j : ℝ)+1)/2)) * k 0)) := by
  let W (x : ℝ) := x^j * Real.exp (-x^2)
  let F (s x : ℝ) := W x * k (x / √s)
  have hj : (-1 : ℝ) < j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hi : Integrable W (volume.restrict (Ioi 0)) := by
    simpa only [W, Real.rpow_natCast, Real.rpow_two] using
      integrableOn_rpow_mul_exp_neg_rpow hj one_le_two
  have hg : (∫ x in Ioi 0, W x) = 1/2 * Real.Gamma (((j : ℝ)+1)/2) := by
    simpa only [W, Real.rpow_natCast, Real.rpow_two] using
      integral_rpow_mul_exp_neg_rpow zero_lt_two hj
  obtain ⟨C, hC⟩ := hb
  have ht : Tendsto (fun s : ℝ => ∫ x in Ioi 0, F s x)
      atTop (𝓝 (∫ x in Ioi 0, W x * k 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖W x‖ * C) ?_ ?_ (hi.norm.mul_const C) ?_
    · filter_upwards with s
      have hw : Continuous W := by unfold W; fun_prop
      exact (hw.measurable.mul (hk.comp (measurable_id.div_const (√s)))).aestronglyMeasurable
    · filter_upwards with s
      filter_upwards with x
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · exact ae_of_all _ fun x => (hc.tendsto.comp
        (Real.tendsto_sqrt_atTop.const_div_atTop x)).const_mul (W x)
  rw [integral_mul_const, hg] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (scale_gaussian j k hs).symm

namespace Watson

variable {r : ℝ → ℝ}

private lemma shifted_square (F : ℝ → ℝ) (H : ℝ) (hz : ∀ᵐ u : ℝ, u ≤ H → F u = 0) :
    (∫ u : ℝ, F u) = ∫ t : ℝ in Ioi 0, 2*t * F (H+t^2) := by
  calc
    _ = ∫ u : ℝ in Ioi H, F u := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [hz] with u hu
      by_cases h : u ∈ Ioi H
      · exact (indicator_of_mem h _).symm
      exact (hu (le_of_not_gt h)).trans (indicator_of_notMem h _).symm
    _ = ∫ y : ℝ in Ioi 0, F (H+y) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self ((Ioi H).indicator F) H]
      congr 1
      funext y
      simp [Set.indicator]
    _ = _ := by
      simpa only [smul_eq_mul, show (2 : ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_two] using
        (integral_comp_rpow_Ioi_of_pos (g := fun y => F (H+y)) zero_lt_two).symm

private lemma local_formula (L : Leading r) (s : ℝ) :
    (∫ u in Iio (L.H+L.d^2), Real.exp (-s*u) * r u) =
      2 * Real.exp (-(s*L.H)) * (∫ t : ℝ in Ioi 0, Real.exp (-s*t^2) * (t^L.j * L.k t)) := by
  let D := Iio (L.H+L.d^2)
  let F (u : ℝ) := Real.exp (-s*u) * D.indicator r u
  have e (u : ℝ) : D.indicator (fun v => Real.exp (-s*v) * r v) u = F u := by
    by_cases h : u ∈ D <;> simp [h, F]
  have hz : ∀ᵐ u : ℝ, u ≤ L.H → F u = 0 := by
    filter_upwards [L.below] with u hu h
    by_cases hd : u ∈ D <;> simp [F, hd, hu h]
  rw [← integral_indicator measurableSet_Iio, funext e, shifted_square F L.H hz,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  dsimp only [F, D]
  rw [show -s * (L.H+t^2) = -(s*L.H) + -s*t^2 by ring, Real.exp_add, ← L.eq t ht]
  ring

/-- The scaled integral of the first neighborhood has a nonzero Gamma coefficient. -/
lemma Leading.local_limit (L : Leading r) :
    Tendsto (fun s : ℝ => (√s)^L.j * Real.exp (s*L.H) *
      (√s * ∫ u in Iio (L.H+L.d^2), Real.exp (-s*u) * r u)) atTop
      (𝓝 (Real.Gamma (((L.j : ℝ)+1)/2) * L.k 0)) := by
  have ht := (gaussian_watson L.j L.meas L.cont L.bounded).const_mul 2
  rw [← mul_assoc, ← mul_assoc, show (2 : ℝ) * (1/2) = 1 by norm_num, one_mul] at ht
  refine ht.congr (fun s => ?_)
  rw [local_formula L, Real.exp_neg, pow_succ]
  field_simp

end Watson

end High

end MMSE
