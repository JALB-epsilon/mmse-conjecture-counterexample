import NFIdentity

/-! # Flatness passes from the whole line to each fixed truncation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace SamplingLaw

namespace GaussianTail

open Metric Low
variable {μ ν : Measure ℝ} {a s d C r : ℝ} {F : ℂ → ℂ → ℂ} {l : Filter ℝ}

def outside (F : ℂ → ℂ → ℂ) (r s : ℝ) :=
  ∫ t : ℝ in (Ioc (-r) r)ᶜ, gauss s t * F s t

def density (C t : ℝ) := C * Real.exp (-1*t^2)

lemma density_integrable (C : ℝ) : Integrable (density C) :=
  (integrable_exp_neg_mul_sq one_pos).const_mul C

private lemma bound_point {t : ℝ} (hr : 0 < r) (ht : t ∈ (Ioc (-r) r)ᶜ)
    (hs : 0 < s) (hc : 0 < C) (hu : C+1 ≤ 1/(4*s))
    (hb : ‖F s t‖ ≤ C * Real.exp (C*t^2)) :
    ‖gauss s t * F s t‖ ≤ ‖gauss s (↑(r/2:ℝ))‖ * density C t := by
  have hr' : r ≤ |t| := by
    by_contra! h
    exact ht ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have he : r^2 ≤ t^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ hr.le hr' 2
  rw [norm_mul,Primitive.real_weight,Primitive.real_weight,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [density,mul_left_comm,mul_left_comm (Real.exp _ : ℝ) C,← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
  have hu' := mul_le_mul_of_nonneg_right hu (sq_nonneg t)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 1/(4*s) by positivity)
  rw [show -t^2/(2*s) = -(2*(1/(4*s)))*t^2 by ring,
    show -(r/2)^2/(2*s) = -(2*(1/(4*s)))*(r/2)^2 by ring]
  linarith [mul_nonneg (show 0 ≤ 1/(4*s) by positivity) (sq_nonneg (r/2))]

private lemma bound_integral (hr : 0 < r) (hs : 0 < s) (hc : 0 < C)
    (hu : C+1 ≤ 1/(4*s))
    (hb : ∀ t : ℝ, ‖F s t‖ ≤ C * Real.exp (C*t^2)) :
    ‖outside F r s‖ ≤ ‖gauss s (↑(r/2:ℝ))‖ * (∫ t, density C t) := by
  have hj := density_integrable C
  have h := hj.const_mul ‖gauss s (↑(r/2:ℝ))‖
  unfold outside
  refine (norm_integral_le_of_norm_le h.integrableOn ?_).trans ?_
  · exact (ae_restrict_mem measurableSet_Ioc.compl).mono
      (fun t ht => bound_point hr ht hs hc hu (hb t))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hj (ae_of_all _ fun t => by change 0 ≤ density C t; unfold density; positivity))
    (norm_nonneg _)


lemma outside_flat (hr : 0 < r) (hc : 0 < C)
    (hb : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t : ℝ, ‖F s t‖ ≤ C * Real.exp (C*t^2)) (n : ℕ) :
    Tendsto (fun s : ℝ => outside F r s / (s:ℂ)^n) (𝓝[>] 0) (𝓝 0) := by
  let M := ∫ t, density C t
  have hl := (Primitive.boundary (half_pos hr).ne' n 1).norm.mul_const M
  rw [norm_zero,zero_mul] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  have hp : 0 < 4*(C+1) := by positivity
  filter_upwards [hb, Primitive.small (one_div_pos.mpr hp)] with s hs hu
  have ht : C+1 ≤ 1/(4*s) := by
    rw [le_div_iff₀ (by linarith [hu.1])]
    linarith [(le_div_iff₀ hp).mp hu.2]
  rw [mul_one,norm_div,norm_div]
  exact (div_le_div_of_nonneg_right (bound_integral hr hu.1 hc ht hs)
    (norm_nonneg _)).trans_eq (div_mul_eq_mul_div _ _ _).symm

theorem transfer (hl : l ≤ 𝓝[>] 0) (hc : 0 < C)
    (hb : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t : ℝ, ‖F s t‖ ≤ C * Real.exp (C*t^2))
    (hi : ∀ s : ℝ, 0 < s → Integrable (fun t : ℝ => gauss s t * F s t))
    (hf : ∀ n : ℕ, Tendsto (fun s : ℝ => (∫ t : ℝ, gauss s t * F s t) / (s:ℂ)^n) l (𝓝 0)) :
    Flat l F := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  intro n
  have h := (hf n).sub ((outside_flat hr hc hb n).mono_left hl)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hl self_mem_nhdsWithin] with s hs
  rw [← sub_div,outside,intervalIntegral.integral_of_le (by linarith [show 0 < r from hr]),
    ← integral_add_compl measurableSet_Ioc (hi s hs),add_sub_cancel_right]

end GaussianTail

end SamplingLaw

end MMSE
