import UYLocal

/-! # Uniform approximation from a single score -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Spectral

open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G a χ : ℂ → ℂ}

lemma weighted_product (ω : ℝ) (u v : ℂ) :
    cost ω * ‖u*v‖ = ‖u‖ * (cost ω * ‖v‖) := by
  rw [norm_mul]
  ring

lemma oscillatory_norm (t : Fin n → ℝ) (w : Fin n → ℂ) (ω : ℝ) :
    ‖∑ i, w i * Complex.exp (-I*t i*ω)‖ ≤ ∑ i, ‖w i‖ := by
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.norm_exp]

lemma spectral_approx (h : Band p H L)
    (ha : p.LocalInverse H L j N a)
    {F : ℂ → ℂ} (hf : LocalHyp L j F) :
    Fits p H L (part p L j N F)
      (Real.exp (L/1000)) (Real.exp (-(95/100)*L)) (Real.exp (-2900*L)) := by
  obtain ⟨n,t,w,hn,ht,hw,he⟩ := h.localApprox j F hf
  refine ⟨n,fun _ => N,t,w,hn,fun _ => ⟨ha.level,ha.cap⟩,ht,hw,fun ω => ?_⟩
  rw [← Finset.sum_mul]
  by_cases hω : |ω| ≤ 4000000*L^2
  · have hp : part p L j N F ω = (if |ω-j| ≤ 200000 then F ω else 0) * p.score N ω := by
      simp only [part,hω,true_and,ite_mul,zero_mul]
    rw [hp,← sub_mul,weighted_product]
    refine (mul_le_mul (he ω hω) (h.score N ha.level ha.cap ω)
      (mul_nonneg (cost_pos ω).le (norm_nonneg _)) (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [h.pos]

  · have hp : part p L j N F ω = 0 := by simp [part,hω]
    rw [hp,zero_sub,norm_neg,weighted_product]
    refine (mul_le_mul ((oscillatory_norm t w ω).trans hw)
      (h.far N ha.level ha.cap ω (le_of_not_ge hω))
      (mul_nonneg (cost_pos ω).le (norm_nonneg _)) (by positivity)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]

end Spectral

end Inverse

end MMSE
