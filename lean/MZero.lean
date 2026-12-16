import MPrecision

/-! # The zero-SNR observation and the variance -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d a b h t u : ℝ} {n m i j k : ℕ}
variable {T C δ r : ℝ}

open Edge
lemma zero_kernel (x y : ℝ) : K 0 x y = density y := by simp [K_eq,density]

lemma zero_average (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    average μ 0 y = ∫ x, x ∂μ := by
  simp only [average,zero_kernel,integral_const,probReal_univ,one_smul]
  rw [integral_const_mul (density y) (fun x : ℝ => x)]
  exact mul_div_cancel_left₀ _ (density_pos y).ne'

lemma density_mass : (∫ y, density y) = 1 := by
  simpa only [show K 0 0 = density from funext (zero_kernel 0)] using K_integral 0 0

lemma zero_mmse (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    mmse μ 0 = ∫ x, (x-(∫ t, t ∂μ))^2 ∂μ := by
  simp only [mmse,risk,cost,zero_average,zero_kernel,integral_const_mul,integral_mul_const,
    density_mass,one_mul]

lemma zero_pair (H : Spaced μ δ) (hδ : 0 < δ) (e : Edge μ δ) :
    pairMM 0 e = w e*((gap e)^2*profile (-(ratio e)/2)) := by
  have hc (y : ℝ) : pair 0 y e = density y*(w e*((gap e)^2*profile (-(ratio e)/2))) := by
    have hh : pair 0 (y+√(0:ℝ)*((L e+R e)/2)) e =
        centeredLoss (gap e) (w e) (ratio e) 0 y :=
      center_pair (p_pos e H hδ) (q_pos e H hδ) le_rfl _ _ _
    simp only [Real.sqrt_zero,zero_mul,add_zero,centeredLoss,neg_zero,Real.exp_zero,mul_one,
      zero_sub] at hh
    rw [hh]
    ring
  simp only [pairMM,hc,integral_mul_const,density_mass,one_mul]

lemma zero_short (hi : Integrable (fun x : ℝ => x^2) μ) (H : Spaced μ δ)
    (hδ : 0 < δ) (hc : narrow μ d δ r) :
    shortMM μ δ 0 = weight μ δ*(d^2*profile (-r/2)) := by
  rw [← (H.terms hδ hi 0).tsum_eq,weight,←tsum_mul_right]
  apply tsum_congr
  intro e
  rw [zero_pair H hδ,hc.1]
  rcases abs_eq_abs.mp (hc.2 e) with h|h
  · rw [h]
  rw [h,neg_neg,neg_div,profile_neg]


end MMSE
