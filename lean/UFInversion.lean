import Mathlib.Analysis.Real.Pi.Bounds
import UFSetup
import UGSetup
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Inversion of profiles under a square root exponential Fourier bound -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

open scoped FourierTransform

variable {f g : ℝ → ℝ} {a b c x y A θ ω : ℝ}

def envelope (ω : ℝ) := Real.exp (-√|ω|)

lemma envelope_int : Integrable envelope := by
  have h : (∫ t, envelope t) = 2 * Real.Gamma (1/(1/2)+1) := by
    rw [← integral_exp_neg_rpow (by norm_num : (0:ℝ) < 1/2),
      ← integral_comp_abs (f:=fun t : ℝ => Real.exp (-t^(1/2:ℝ)))]
    simp only [envelope,Real.sqrt_eq_rpow]
  by_contra hn
  exact (ne_of_gt (mul_pos (show (0:ℝ)<2 by norm_num)
    (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/(1/2)+1)))) (h.symm.trans (integral_undef hn))

lemma spec_eq (f : ℝ → ℝ) (w : ℝ) :
    𝓕 (fun x => (f x : ℂ)) w = spec f (2*π*w) := by
  rw [Real.fourier_real_eq_integral_exp_smul,spec]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul]
  push_cast
  ring_nf

lemma Small.nn (h : Small f b) : 0 ≤ b :=
  (mul_nonneg (cost_pos 0).le (norm_nonneg _)).trans (h.bound 0)

lemma Small.fourier_bound (h : Small f b) (w : ℝ) :
    ‖𝓕 (fun x => (f x : ℂ)) w‖ ≤ envelope w * b := by
  rw [spec_eq]
  have he : 1 ≤ envelope w * cost (2*π*w) := by
    rw [envelope,cost,← Real.exp_add,Real.one_le_exp_iff]
    have hw : |w| ≤ π * |2*π*w| := by
      rw [abs_mul,abs_of_pos (show 0 < 2*π by positivity),← mul_assoc]
      have hp : 1 ≤ π * (2*π) := by nlinarith [Real.pi_gt_three]
      exact (le_mul_of_one_le_left (abs_nonneg w) hp)
    linarith [Real.sqrt_le_sqrt hw,Real.sqrt_nonneg |w|]
  have hh := mul_le_mul_of_nonneg_left (h.bound (2*π*w))
    (show 0 ≤ envelope w from (Real.exp_pos _).le)
  rw [← mul_assoc] at hh
  exact (le_mul_of_one_le_left (norm_nonneg _) he).trans hh

lemma Small.uniform (h : Small f b) (x : ℝ) :
    |f x| ≤ (∫ t, envelope t) * b := by
  let u := fun t : ℝ => (f t : ℂ)
  have hm : StronglyMeasurable (𝓕 u) := by
    have hc : Continuous (Function.uncurry
        (fun w v : ℝ => Complex.exp (↑(-2 * π * v * w) * Complex.I) • u v)) := by
      have hu : Continuous u := Complex.continuous_ofReal.comp h.cont
      unfold Function.uncurry
      fun_prop
    rw [show 𝓕 u = _ from funext (Real.fourier_real_eq_integral_exp_smul u)]
    exact hc.stronglyMeasurable.integral_prod_right
  have hi : Integrable (𝓕 u) :=
    (envelope_int.mul_const b).mono' hm.aestronglyMeasurable (ae_of_all _ h.fourier_bound)
  have he := congrFun (Continuous.fourierInv_fourier_eq
    (show Continuous u from Complex.continuous_ofReal.comp h.cont) h.int.ofReal hi) x
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq] at he
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  change ‖u x‖ ≤ _
  rw [←he]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Circle.norm_smul]
  rw [← integral_mul_const]
  exact integral_mono hi.norm (envelope_int.mul_const _) h.fourier_bound

theorem inversion : Inversion Small := by
  refine ⟨∫ t, envelope t,integral_nonneg fun _ => (Real.exp_pos _).le,?_⟩
  exact fun _ _ _ h x => h.uniform x

end Inverse

end MMSE
