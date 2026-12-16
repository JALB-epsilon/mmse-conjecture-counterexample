import UYSingle

/-! # Reconstruction on a single Gaussian window -/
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
variable {M : ℝ} {b : ℂ → ℂ}

lemma part_error (h : Band p H L) (hg : Target L G) (hw : Window L j χ)
    (he : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
      a z * p.score N z + b z * p.score M z = 1) (ω : ℝ) :
    cost ω * ‖χ ω * G ω -
      (part p L j N (localized χ G a) ω + part p L j M (localized χ G b) ω)‖ ≤
        Real.exp (-4000*L) := by
  by_cases hr : |ω| ≤ 4000000*L^2
  · by_cases hx : |ω-j| ≤ 200000
    · have hs := he ω hx (by simp)
      have ht : part p L j N (localized χ G a) ω + part p L j M (localized χ G b) ω =
          χ ω * G ω := by
        simp only [part,hr,hx,and_self,↓reduceIte,localized]
        rw [mul_assoc (χ ω * G ω),mul_assoc (χ ω * G ω),← mul_add,hs,mul_one]
      rw [ht,sub_self,norm_zero,mul_zero]
      exact (Real.exp_pos _).le
    · simp only [part,hx,and_false,↓reduceIte,add_zero,sub_zero,weighted_product]
      have ht := hw.edge ω (by simp)
        (by rw [Complex.ofReal_re]; linarith [lt_of_not_ge hx])
      refine (mul_le_mul ht (hg.real ω) (mul_nonneg (cost_pos ω).le (norm_nonneg _))
        (by positivity)).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [h.pos]
  · simp only [part,hr,false_and,↓reduceIte,add_zero,sub_zero,weighted_product]
    exact (mul_le_of_le_one_left (mul_nonneg (cost_pos ω).le (norm_nonneg _))
      (hw.real ω)).trans (hg.far ω (by nlinarith [lt_of_not_ge hr,sq_nonneg L]))


lemma exp_factor {x y c : ℝ} (h : x + c ≤ y + 1) : c * Real.exp x ≤ Real.exp y := by
  have hu : c ≤ Real.exp (y-x) := by linarith [Real.add_one_le_exp (y-x)]
  exact (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,sub_add_cancel])

theorem window_approx (h : Band p H L) (hg : Target L G) (hw : Window L j χ)
    (ha : p.LocalInverse H L j N a) (hb : p.LocalInverse H L j M b)
    (he : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
      a z * p.score N z + b z * p.score M z = 1) :
    Fits p H L (fun ω => χ ω * G ω)
      (Real.exp (L/500)) (Real.exp (-(94/100)*L)) (Real.exp (-2500*L)) := by
  have h₁ := spectral_approx h ha (local_hyp h hg hw ha)
  have h₂ := spectral_approx h hb (local_hyp h hg hw hb)
  have hu := (h₁.add h₂).adjust (part_error h hg hw he)
  refine hu.mono le_rfl (exp_factor (by linarith [h.large]))
    (exp_factor (by linarith [h.large])) ?_
  have ht : Real.exp (-4000*L) ≤ Real.exp (-2900*L) :=
    Real.exp_le_exp.mpr (by linarith [h.pos])
  exact (le_trans (by linarith : Real.exp (-4000*L) + 2*Real.exp (-2900*L) ≤
    3 * Real.exp (-2900*L)) (exp_factor (by linarith [h.large])))

end Spectral

end Inverse

end MMSE
