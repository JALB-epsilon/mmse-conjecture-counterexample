import MCommon
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Normal convergence of the unbounded log-ratio series -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b d δ s t r x y z h T C : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Edge

lemma norm_ccos (v : ℂ) : ‖Complex.cos v‖ ≤ Real.exp |v.im| := by
  rw [Complex.cos,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le _ _).trans
  rw [Complex.norm_exp,Complex.norm_exp]
  simp only [Complex.mul_I_re,Complex.neg_im,neg_neg]
  linarith [Real.exp_le_exp.mpr (le_abs_self v.im),Real.exp_le_exp.mpr (neg_le_abs v.im)]

lemma weight_exp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    √(p*q)*Real.exp (Real.log (p/q)/2) = p := by
  rw [Real.exp_half,Real.exp_log (div_pos hp hq),←Real.sqrt_mul (by positivity),
      show p*q*(p/q)=p^2 by field_simp,Real.sqrt_sq hp.le]

lemma weight_abs {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    √(p*q)*Real.exp (|Real.log (p/q)|/2) ≤ p+q := by
  rcases le_total 0 (Real.log (p/q)) with h|h
  · rw [abs_of_nonneg h,weight_exp hp hq]; linarith
  rw [abs_of_nonpos h,←Real.log_inv,inv_div,mul_comm p q,weight_exp hq hp];linarith

namespace Mixture
variable (P : Mixture ι)

def Strip := Summable fun i => P.w i*Real.exp (|P.r i|/2)

lemma analytic (hp : P.Strip) : AnalyticOnNhd ℝ P.oscillation univ := by
  let U := {z : ℂ | |z.im| < 1/2}
  let F := fun i (z : ℂ) => (P.w i:ℂ)*Complex.cos ((P.r i:ℂ)*z)
  have ho : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  have hf (i) : DifferentiableOn ℂ (F i) U := by
    unfold F
    fun_prop
  have hl (i) (z : ℂ) (hz : z ∈ U) : ‖F i z‖ ≤ P.w i*Real.exp (|P.r i|/2) := by
    rw [show F i z = _ from rfl,norm_mul,Complex.norm_of_nonneg (P.w_pos i).le]
    apply mul_le_mul_of_nonneg_left _ (P.w_pos i).le
    apply (norm_ccos _).trans
    rw [Real.exp_le_exp,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
    change |z.im| < 1/2 at hz
    nlinarith [mul_le_mul_of_nonneg_left hz.le (abs_nonneg (P.r i))]
  have hs := (Complex.differentiableOn_tsum_of_summable_norm hp hf ho hl).analyticOnNhd ho
  have he : P.oscillation = fun t : ℝ => (∑' i, F i t).re := by
    ext t
    have hc : (P.oscillation t:ℂ) = ∑' i, F i t := by
      simp only [oscillation,Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_cos,F]
    rw [←hc,Complex.ofReal_re]
  rw [he]
  exact fun t _ => (hs t (by simp [U])).re_ofReal

lemma neg (t : ℝ) : P.oscillation (-t) = P.oscillation t := by simp [oscillation]
end Mixture

lemma Spaced.strip (H : Spaced μ d) (hd : 0 < d) : (H.mix hd).Strip := by
  obtain ⟨ha,hb⟩ := H.endpoints hd
  apply ((ha.add hb).mul_left (2*d)).of_nonneg_of_le
  · intro e
    exact mul_nonneg ((H.mix hd).w_pos e).le (Real.exp_pos _).le
  intro e
  change gap e*w e*Real.exp (|ratio e|/2) ≤ 2*d*(p e+q e)
  rw [mul_assoc]
  exact mul_le_mul (short e).le (weight_abs (p_pos e H hd) (q_pos e H hd))
    (mul_nonneg (w_pos e H hd).le (Real.exp_pos _).le) (by positivity)


end MMSE
