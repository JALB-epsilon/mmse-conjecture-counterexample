import UFTransform

/-! # Passing from uniform sector estimates to a global Fourier bound -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

open Complex (I)
variable {F : ℂ → ℂ} {A B K a b x y θ : ℝ} {f : ℝ → ℝ} {ζ : ℂ}

lemma log_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ δ*L := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hδ, eventually_ge_atTop (0:ℝ)] with L h hL
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg hL] at h
  exact (le_abs_self _).trans h

lemma width_eventually (C : ℝ) (h : 0 < C) :
    ∀ᶠ A : ℝ in atTop, A+10*Real.log A+4 ≤ A+C*A := by
  filter_upwards [log_small (show 0 < C/20 by positivity),
    eventually_ge_atTop (8/C)] with A ha hA
  have hh := (div_le_iff₀ h).mp hA
  nlinarith

lemma abs_exp_min (x : ℝ) :
    min (Real.exp x) (Real.exp x)⁻¹ = Real.exp (-|x|) := by
  rw [← Real.exp_neg]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,min_eq_right (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonpos hx,neg_neg,min_eq_left (Real.exp_le_exp.mpr (by linarith))]

theorem sector_conversion : SectorConversion Small := by
  filter_upwards [eventually_ge_atTop (16:ℝ),width_eventually 1 one_pos] with A hA hh
  intro F f b hb ha he ht
  have H : LogBound A 0 b F := by
    refine ⟨hA,hb,ha,?_⟩
    intro z hz
    simpa only [zero_mul,Real.exp_zero,one_mul,Complex.norm_exp,abs_exp_min] using
      ht (Complex.exp z) (log_sector hA hz)
  apply (H.small le_rfl he).mono
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  have hp : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma rate_absorb {b C K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, C * Real.exp (b*x) ≤ Real.exp ((b+K)*x) := by
  filter_upwards [eventually_ge_atTop (C/K)] with x hx
  rw [add_mul,Real.exp_add,mul_comm (Real.exp (b*x))]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith [(div_le_iff₀ hK).mp hx,Real.add_one_le_exp (K*x)]

lemma const_exp_bound (C : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, C ≤ Real.exp (b*x) := by
  simpa using rate_absorb (C:=C) (b:=0) hb

lemma log_five (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, K*(1+Real.log L) ≤ δ*L := by
  by_cases hK : K ≤ 0
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L h
    exact (mul_nonpos_of_nonpos_of_nonneg hK (by linarith [Real.log_nonneg h])).trans
      (mul_nonneg hδ.le (by linarith))
  have hp := lt_of_not_ge hK
  filter_upwards [log_small (show 0 < δ/2/K by positivity),
    eventually_ge_atTop (2*K/δ)] with L h ha
  have hu := mul_le_mul_of_nonneg_left h hp.le
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at hu
  nlinarith [(div_le_iff₀ hδ).mp ha]


end Inverse

end MMSE
