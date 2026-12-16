import UTWindow

/-! # Truncation of the unit Gaussian mass on a long interval -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace GaussianWindow

variable {L b x y j t R : ℝ} {z : ℂ} {S : Set ℝ} {n : ℕ}

lemma density_comparison (b x t : ℝ) :
    density b x t = 2 * Real.exp (-(3/8)*b*(t-x)^2) * density (b/4) x t := by
  have he : √(b/4) = √b / 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_eq_rpow]
    norm_num
  have hg : gk b t x = Real.exp (-(3/8)*b*(t-x)^2) * gk (b/4) t x := by
    unfold gk
    rw [← Real.exp_add]
    congr 1
    ring
  rw [density,density,he,hg]
  ring

lemma density_tail (hL : 1 ≤ L) (ht : 200000 ≤ |t-x|) :
    density (precision L) x t ≤ Real.exp (-3000*L) * density (precision L/4) x t := by
  have htd : 200000^2 ≤ (t-x)^2 := by
    rw [← sq_abs (t-x)]
    exact pow_le_pow_left₀ (by norm_num) ht 2
  rw [density_comparison]
  refine mul_le_mul_of_nonneg_right ?_ (density_nonneg _ _ _)
  have he : 2 ≤ Real.exp (3000*L) := by linarith [Real.add_one_le_exp (3000*L)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold precision
  linarith [mul_le_mul_of_nonneg_left htd (show 0 ≤ L by linarith)]


lemma density_missing (hL : 1 ≤ L) (hs : MeasurableSet S)
    (ht : ∀ t ∈ Sᶜ, 200000 ≤ |t-x|) :
    1 - (∫ t in S, density (precision L) x t) ≤ Real.exp (-3000*L) := by
  have hb := precision_pos (show 0 < L by linarith)
  have hb' := div_pos hb (by norm_num : (0:ℝ)<4)
  have hi := density_integrable hb x
  have hj := (density_integrable hb' x).const_mul (Real.exp (-3000*L))
  have he := integral_add_compl hs hi
  rw [density_integral hb x] at he
  have hu := setIntegral_mono_on hi.integrableOn hj.integrableOn hs.compl
    (fun t hm => density_tail hL (ht t hm))
  rw [integral_const_mul] at hu
  exact (le_of_eq (by linarith :
    1 - (∫ t in S, density (precision L) x t) =
      ∫ t in Sᶜ, density (precision L) x t)).trans
    (hu.trans (mul_le_of_le_one_right (Real.exp_pos _).le (density_subprob hb' x _)))

lemma central_coverage (hL : 3 ≤ L) (hR : 60000*L^2 ≤ R) (hx : |x| ≤ 30000*L^2) :
    1 - (∫ t in Ioc (-R) R, density (precision L) x t) ≤ Real.exp (-3000*L) := by
  refine density_missing (by linarith) measurableSet_Ioc fun t ht => ?_
  have ht' : R ≤ |t| := by
    by_contra! hn
    exact ht ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  have hu := abs_add_le (t-x) x
  rw [sub_add_cancel] at hu
  nlinarith

end GaussianWindow

end Inverse

end MMSE
