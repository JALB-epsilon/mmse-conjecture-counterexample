import UTCompact
import UBLower

/-! # Local inverses near both unbounded ends of the strip -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Complex (I)
variable {k J : ℕ} {d H L N M K R j B C h : ℝ} {ζ : ℂ} {p : Pattern k d}

open scoped ComplexConjugate

lemma score_reflect (p : Pattern k d) (N : ℝ) (ζ : ℂ) :
    p.score N (-conj ζ) = conj (p.score N ζ) := by
  erw [score,score,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul,← Complex.exp_conj,map_neg,Complex.conj_I,Complex.conj_ofReal]
  ring_nf

lemma two_sided_lower (p : Pattern k d) (hk : 2*(250000+2) < (k:ℝ)) :
    ∃ J : ℕ, ∀ᶠ N : ℝ in atTop, ∀ j : ℝ, N^2/π = |j| → ∀ ζ : ℂ,
      |ζ.re-j| ≤ 200000 → |ζ.im| ≤ 100000 →
        Real.exp (-2*N) / N^J ≤ ‖p.score N ζ‖ := by
  obtain ⟨J,hJ⟩ := p.moving_lower hk
  refine ⟨J,hJ.mono ?_⟩
  intro N hn j hj ζ hr hi
  rcases le_total 0 j with h|h
  · exact hn ζ (by rw [hj,abs_of_nonneg h]; linarith) (by linarith)
  · have hb := hn (-conj ζ) (by
      rw [hj, abs_of_nonpos h, Complex.neg_re, Complex.conj_re, neg_sub_neg, abs_sub_comm]
      linarith) (by simp only [Complex.neg_im,Complex.conj_im,neg_neg]; linarith)
    rwa [p.score_reflect,Complex.norm_conj] at hb


lemma scaled_power_budget (J : ℕ) {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, (A*L)^J ≤ Real.exp (L/b) := by
  have ht : Tendsto (fun L : ℝ => A*L) atTop atTop := tendsto_id.const_mul_atTop hA
  filter_upwards [ht.eventually (power_budget J (mul_pos hA hb))] with L h
  rw [show -(A*L)/(A*b) = -(L/b) by field_simp,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at h
  exact h

lemma radius_cap (hL : 0 ≤ L) (hj : |j| ≤ 61000*L^2) : √(π*|j|) ≤ 500*L := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg j),sq_nonneg L]

lemma inverse_bound (hN : 0 < N) (hj : N = √(π*|j|))
    (hJ : N^J ≤ Real.exp (L/100))
    (hs : Real.exp (-2*N) / N^J ≤ ‖p.score N ζ‖) :
    p.score N ζ ≠ 0 ∧ ‖(p.score N ζ)⁻¹‖ ≤ cost j * Real.exp (L/100) := by
  have hx : 0 < Real.exp (-2*N) / N^J := by positivity
  refine ⟨norm_pos_iff.mp (hx.trans_le hs), ?_⟩
  rw [norm_inv,← one_div]
  refine (one_div_le_one_div_of_le hx hs).trans ?_
  rw [one_div,inv_div,neg_mul,Real.exp_neg,div_inv_eq_mul,mul_comm,cost,← hj]
  exact mul_le_mul_of_nonneg_left hJ (by positivity)

end Pattern

end Inverse

end MMSE
