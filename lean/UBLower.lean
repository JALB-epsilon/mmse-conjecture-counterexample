import UBScore
import UMLower

/-! # Uniform lower bound on moving frequency boxes for the packet -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d}

private lemma polynomial_margin {c : ℝ} (hc : 0 < c) (A : ℝ) (j : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      Real.exp (-2*N) / N^(j+1) + A * N^5 * Real.exp (-9*N/4) ≤
        c * Real.exp (-N) * (Real.exp (-N) / N^j) := by
  have h₁ : Tendsto (fun N : ℝ => 1/N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun N : ℝ => N^(j+5) * Real.exp (-(1/4)*N)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((j+5:ℕ):ℝ) (1/4) (by norm_num)
  have hl := h₁.add (h₂.const_mul A)
  rw [mul_zero,add_zero] at hl
  filter_upwards [eventually_gt_atTop (0:ℝ),hl.eventually (gt_mem_nhds hc)] with N hN h
  have he : Real.exp (-9*N/4) = Real.exp (-2*N) * Real.exp (-(1/4)*N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he' : Real.exp (-2*N) = Real.exp (-N) * Real.exp (-N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (1/N + A*(N^(j+5)*Real.exp (-(1/4)*N))) * (Real.exp (-2*N) / N^j) := by
      rw [he,pow_succ N j,pow_add N j 5]
      field_simp
    _ ≤ c * (Real.exp (-2*N) / N^j) := mul_le_mul_of_nonneg_right h.le (by positivity)
    _ = _ := by rw [he']; ring

lemma modelFactor_norm (p : Pattern k d) (N : ℝ) :
    ‖p.modelFactor N‖ = (2*p.base.w 1 / √(2*π)) * Real.exp (-N) := by
  rw [modelFactor,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (p.tiny_pos N).le,Real.norm_of_nonneg (Real.sqrt_nonneg _),tiny]
  ring

/-- The packet score has no zeros on any fixed-width box around N²/π,
with a quantitative lower bound uniform throughout the box. -/
theorem moving_lower (p : Pattern k d) (hk : 2*(K+2) < (k:ℝ)) :
    ∃ J : ℕ, ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ,
      |ζ.re-N^2/π| ≤ K → |ζ.im| ≤ K → Real.exp (-2*N) / N^J ≤ ‖p.score N ζ‖ := by
  obtain ⟨C,hC,hN⟩ := p.regularAt_eventually
  obtain ⟨j,hj⟩ := Mellin.lower K K
  have hw := p.base.pos 1 p.pos
  have hc : 0 < 2*p.base.w 1 / √(2*π) := by positivity
  refine ⟨j+1,?_⟩
  filter_upwards [hN,hj,tilt_eventually hC K,polynomial_margin hc (p.movingCost C K) j]
    with N hr hlo htilt hm
  intro ζ h₁ h₂
  have hu := hr.moving_error hk (htilt ζ h₁ h₂)
  have hl := mul_le_mul_of_nonneg_left (hlo ζ h₁ h₂) (norm_nonneg (p.modelFactor N))
  rw [← norm_mul, p.modelFactor_norm] at hl
  have he := norm_sub_norm_le (p.modelFactor N * Mellin.tail N ζ (logistic N)) (p.score N ζ)
  rw [norm_sub_rev] at he
  linarith

end Pattern

end Inverse

end MMSE
