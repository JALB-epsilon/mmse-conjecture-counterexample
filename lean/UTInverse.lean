import UTMoving

/-! # Uniform local inversion of packet scores on a long frequency band -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Complex (I)
variable {k J : ℕ} {d H L N M K R j B C h : ℝ} {ζ : ℂ} {p : Pattern k d}

/-- On each rectangle centered in the prescribed band a pair of scores generates
the constant function, with the coefficients bounded on the whole rectangle. -/
theorem local_inverse (p : Pattern k d) (hk : 2*(250000+2) < (k:ℝ))
    (ha : ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ 250000 → AnalyticAt ℂ (p.score N) ζ)
    (H : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℝ, |j| ≤ 61000*L^2 →
      ∃ N₁ N₂ : ℝ, ∃ a₁ a₂ : ℂ → ℂ,
      p.LocalInverse H L j N₁ a₁ ∧ p.LocalInverse H L j N₂ a₂ ∧
      ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
        a₁ z * p.score N₁ z + a₂ z * p.score N₂ z = 1 := by
  obtain ⟨J,hl⟩ := p.two_sided_lower hk
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hl.and (ha.and
    ((eventually_ge_atTop H).and (eventually_gt_atTop (0:ℝ)))))
  filter_upwards [p.bounded_inverse hk ha H (A^2/π), eventually_ge_atTop (0:ℝ),
    scaled_power_budget J (by norm_num : (0:ℝ)<500) (by norm_num : (0:ℝ)<100)]
    with L hc hL he
  intro j hj
  rcases le_total |j| (A^2/π) with h|h
  · exact hc j h
  let N := √(π*|j|)
  have hN : A ≤ N := by
    rcases le_total A 0 with h'|h'
    · exact h'.trans (Real.sqrt_nonneg _)
    rw [div_le_iff₀ Real.pi_pos,mul_comm] at h
    exact (Real.le_sqrt h' (by positivity)).mpr h
  have hJ : N^2/π = |j| := by
    rw [show N^2 = π*|j| from Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨hlo,han,hH,hp⟩ := hA N hN
  have hu := radius_cap hL hj
  have hv := (pow_le_pow_left₀ hp.le hu J).trans he
  have hb (z : ℂ) (hr : |z.re-j| ≤ 200000) (hi : |z.im| ≤ 100000) :=
    inverse_bound hp (j:=j) rfl hv (hlo j hJ z hr hi)
  refine ⟨N,N,(p.score N)⁻¹,fun _ => 0,
    ⟨hH,hu,fun z hr hi => (han z (by linarith)).inv (hb z hr hi).1,
      fun z hr hi => (hb z hr hi).2⟩,⟨hH,hu,fun _ _ _ => analyticAt_const,?_⟩,?_⟩
  · intro z _ _
    exact (norm_zero (E:=ℂ)).le.trans (mul_nonneg (cost_pos j).le (Real.exp_pos _).le)
  · intro z hr hi
    rw [Pi.inv_apply, zero_mul,add_zero,inv_mul_cancel₀ (hb z hr hi).1]

end Pattern

end Inverse

end MMSE
