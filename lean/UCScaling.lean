import UCMellin

/-! # Scaling the two Mellin profiles and subtracting their integrals -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

variable {h M : ℝ} {n : ℕ}

namespace Mellin

lemma integrable_pieces {f : ℝ → ℂ} {B b : ℝ} (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : Measurable f)
    (h₀ : ∀ u : ℝ, 0 < u → u ≤ 1 → ‖f u‖ ≤ A)
    (h₁ : ∀ u : ℝ, 1 ≤ u → ‖f u‖ ≤ B * (u^n * Real.exp (-u/b))) :
    IntegrableOn f (Ioi 0) := by
  have hi := ((moment_integrable 0 hb).const_mul (A*Real.exp (1/b))).add
    ((moment_integrable n hb).const_mul B)
  refine Integrable.mono' hi hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change 0 < u at hu
  rw [Pi.add_apply]
  rcases le_total u 1 with h|h
  · refine le_add_of_le_of_nonneg ((h₀ u hu h).trans ?_) (by positivity)
    rw [pow_zero, one_mul, mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right hA (Real.one_le_exp_iff.mpr ?_)
    rw [← add_div]
    exact div_nonneg (by linarith) hb.le
  · exact le_add_of_nonneg_of_le (by positivity) (h₁ u h)

end Mellin

namespace Pattern

variable {p : Pattern k d}

private lemma norm_power (h : p.RegularAt C M) (hk : 2 ≤ k) (ht : 0 < t) :
    ‖p.normalized M t‖ ≤
      (p.localBound C*M^4 + p.sizeBound C*d^(k-2)) * (√t)^(k-2) := by
  have hd : 0 < d := by linarith [p.radius]
  have hc := p.localBound_nonneg h.C_pos
  have hb := p.sizeBound_nonneg h.C_pos
  rw [add_mul]
  rcases le_total (√t*d) 1 with hs|hs
  · exact le_add_of_le_of_nonneg (h.small_scaled hk ht hs) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ((h.size ht).trans ?_)
  rw [mul_assoc, ← mul_pow, mul_comm d]
  exact le_mul_of_one_le_right hb (one_le_pow₀ hs)

lemma RegularAt.scaled_int (h : p.RegularAt C M) (hk : 2*(n+1) ≤ k) (hz : |ζ.im| ≤ n)
    (hN : 1 ≤ N) :
    IntegrableOn (fun u => Mellin.wave ζ u * p.normalized M (N*u)) (Ioi 0) := by
  have hn : 0 < N := by linarith
  have hd : 0 < d := by linarith [p.radius]
  have hc := p.localBound_nonneg h.C_pos
  have hb := p.sizeBound_nonneg h.C_pos
  have ha := p.highBound_nonneg
  let A := p.localBound C*M^4 + p.sizeBound C*d^(k-2)
  have hA : 0 ≤ A := by unfold A; positivity
  refine Mellin.integrable_pieces (n := n) (A := A * (√N)^(k-2))
    (B := p.highBound * M^4 * Real.exp M) (by norm_num : (0:ℝ)<512)
    (by positivity) (by positivity)
    ((Mellin.wave_measurable ζ).mul ((p.normalized_measurable M).comp (by fun_prop))) ?_ ?_
  · intro u hu hu'
    rw [norm_mul]
    have hrt : (√u)^(k-2) ≤ u^n := by
      convert pow_le_pow_of_le_one (Real.sqrt_nonneg u) (Real.sqrt_le_one.mpr hu')
        (show 2*n ≤ k-2 by omega) using 1
      rw [pow_mul, Real.sq_sqrt hu.le]
    refine (mul_le_mul (Mellin.wave_small hz hu hu')
      (norm_power h (by omega) (mul_pos hn hu)) (norm_nonneg _) (by positivity)).trans ?_
    rw [Real.sqrt_mul hn.le, mul_pow]
    calc
      _ ≤ (u^n)⁻¹ * (A * ((√N)^(k-2) * u^n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrt (by positivity)) hA) (by positivity)
      _ = _ := by field_simp
  · intro u hu
    have hu' : 0 < u := by linarith
    have h₁ : u ≤ N*u := le_mul_of_one_le_left hu'.le hN
    rw [norm_mul]
    refine (mul_le_mul (Mellin.wave_large hz hu) (h.high_scaled (mul_pos hn hu'))
      (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ u^n * (p.highBound * M^4 * Real.exp (M-N*u/128)) :=
        mul_le_mul_of_nonneg_left (div_le_self (by positivity) (hu.trans h₁)) (by positivity)
      _ ≤ u^n * (p.highBound * M^4 * Real.exp (M + -u/512)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (by positivity)) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring


open Complex (I)

lemma scaledIntegral_score (hN : p.RegularAt C N) (hM : p.RegularAt C (h*N))
    (hk : 2*(n+1) ≤ k) (hz : |ζ.im| ≤ n) :
    p.scaledIntegral h N ζ = (N : ℂ)^(-1+I*ζ) *
      (p.score N ζ / (tiny p.base N : ℂ) - p.score (h*N) ζ / (tiny p.base (h*N) : ℂ)) := by
  unfold scaledIntegral scaledGap
  simp_rw [mul_sub]
  rw [integral_sub (hN.scaled_int hk hz hN.N_ge) (hM.scaled_int hk hz hN.N_ge),
    p.scaled_single_integral N ζ hN.N_pos, p.scaled_single_integral (h*N) ζ hN.N_pos]

/-- Joint limit for the normalized scores at two perturbation scales. -/
theorem score_gap_limit (p : Pattern k d) (hh : 1 ≤ h) (hk : 2*(n+1)+1 ≤ k)
    (hz : |ζ.im| < n) :
    Tendsto (fun z : ℝ × ℂ => (z.1 : ℂ)^(-1+I*z.2) *
      (p.score z.1 z.2 / (tiny p.base z.1 : ℂ) -
        p.score (h*z.1) z.2 / (tiny p.base (h*z.1) : ℂ)))
      (atTop ×ˢ 𝓝 ζ) (𝓝 (-(∫ u in (2:ℝ)..2*h, (u : ℂ)^(-I*ζ)))) := by
  obtain ⟨C, _, hr⟩ := p.regularAt_eventually
  have htop : Tendsto (fun N : ℝ => h*N) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  have hζ : ∀ᶠ w : ℂ in 𝓝 ζ, |w.im| ≤ n :=
    Complex.continuous_im.abs.continuousAt.eventually (ge_mem_nhds hz)
  refine (p.scaledIntegral_limit hh hk hz).congr' ?_
  filter_upwards [tendsto_fst.eventually hr, tendsto_fst.eventually (htop.eventually hr),
    tendsto_snd.eventually hζ] with z hN hM hw
  exact scaledIntegral_score hN hM (by omega) hw

end Pattern

end Inverse

end MMSE
