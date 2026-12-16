import UCSmall

/-! # Common integrable bounds for the scaled profile differences -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Pattern

variable {p : Pattern k d} {h M : ℝ} {n : ℕ}

def scaledGap (p : Pattern k d) (h N u : ℝ) :=
  p.normalized N (N*u) - p.normalized (h*N) (N*u)

/-- Any fixed power is ultimately absorbed by an exponential of smaller rate. -/
lemma power_budget (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, x^n * Real.exp (-x/b) ≤ 1 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1/b) (by positivity)
  filter_upwards [h.eventually (ge_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx
  rwa [Real.rpow_natCast, show -(1/b)*x = -x/b by ring] at hx

private lemma small_one (hM : p.RegularAt C M) (hN : 1 ≤ N) (hd : d ≤ N)
    (hh : 1 ≤ h) (hMN : M ≤ h*N) (hk : 2*(n+1)+1 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 1) (hz : N^(k+4) * √u ≤ 1) :
    ‖p.normalized M (N*u)‖ ≤ p.localBound C * h^4 * u^n := by
  have hn : 0 < N := by linarith
  have hl := p.localBound_nonneg hM.C_pos
  have hd' : 0 < d := by linarith [p.radius]
  have hrt : √(N*u) ≤ N*√u := by
    rw [Real.sqrt_mul hn.le]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨hn.le, by nlinarith⟩) (by positivity)
  have hc : √(N*u)*d ≤ 1 := by
    calc
      _ ≤ N*√u*N := mul_le_mul hrt hd hd'.le (by positivity)
      _ = N^2 * √u := by ring
      _ ≤ N^(k+4) * √u :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (by omega)) (by positivity)
      _ ≤ 1 := hz
  refine (hM.small_scaled (by omega) (mul_pos hn hu) hc).trans ?_
  have hrt' := pow_le_pow_of_le_one (Real.sqrt_nonneg u) (Real.sqrt_le_one.mpr hu')
    (show 2*n+1 ≤ k-2 by omega)
  have hm := hM.N_pos
  have hh' : 0 < h := by linarith
  calc
    _ ≤ p.localBound C * (h*N)^4 * (N*√u)^(k-2) := by gcongr
    _ = p.localBound C * h^4 * (N^(k-2+4) * (√u)^(k-2)) := by
      rw [mul_pow, mul_pow, pow_add]
      ring
    _ ≤ p.localBound C * h^4 * (N^(k+4) * (√u)^(2*n+1)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_right₀ hN (by omega)) hrt' (by positivity) (by positivity))
        (by positivity)
    _ = p.localBound C * h^4 * u^n * (N^(k+4) * √u) := by
      rw [pow_succ (√u), pow_mul, Real.sq_sqrt hu.le]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hz

def lowCost (p : Pattern k d) (C h : ℝ) :=
  2 * p.localBound C * h^4 + 2 * errorCost d C * p.incrementMass

lemma lowCost_nonneg (p : Pattern k d) (hC : 0 < C) (h : ℝ) : 0 ≤ p.lowCost C h := by
  have := p.localBound_nonneg hC
  have := errorCost_nonneg d hC
  have := p.incrementMass_nonneg
  unfold lowCost
  positivity

private lemma cancellation_pow (hN : 1 ≤ N) (hu : 0 < u)
    (hz : 1 ≤ N^(k+4) * √u)
    (hp : N^((k+4)*(2*n)) * Real.exp (-N/2) ≤ 1) :
    Real.exp (-N/2) ≤ u^n := by
  have hn : 0 < N := by linarith
  have he : (N^(k+4)*√u)^(2*n) = N^((k+4)*(2*n))*u^n := by
    rw [mul_pow, ← pow_mul, pow_mul (√u), Real.sq_sqrt hu.le]
  rw [← mul_le_mul_iff_right₀ (show 0 < N^((k+4)*(2*n)) by positivity), ← he]
  exact hp.trans (one_le_pow₀ hz)

/-- The power law from matched moments controls the very smallest arguments.
Beyond that range the first variations cancel up to exponentially small error. -/
private lemma small_gap (h₁ : p.RegularAt C N) (h₂ : p.RegularAt C (h*N))
    (hd : d ≤ N) (hh : 1 ≤ h) (hk : 2*(n+1)+1 ≤ k)
    (hp : N^((k+4)*(2*n)) * Real.exp (-N/2) ≤ 1)
    (hu : 0 < u) (hu' : u ≤ 1) :
    ‖p.scaledGap h N u‖ ≤ p.lowCost C h * u^n := by
  have hn := h₁.N_pos
  have hl := p.localBound_nonneg h₁.C_pos
  have he := errorCost_nonneg d h₁.C_pos
  have hi := p.incrementMass_nonneg
  have hN : N ≤ h*N := le_mul_of_one_le_left hn.le hh
  rw [scaledGap, lowCost, add_mul]
  rcases le_total (N^(k+4) * √u) 1 with hz|hz
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (norm_sub_le _ _).trans
      ((add_le_add (small_one h₁ h₁.N_ge hd hh hN hk hu hu' hz)
        (small_one h₂ h₁.N_ge hd hh le_rfl hk hu hu' hz)).trans_eq (by ring))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (h₁.normalized_diff_small h₂ hN (mul_pos hn hu)
      (mul_le_of_le_one_right hn.le hu')).trans
      (mul_le_mul_of_nonneg_left (cancellation_pow h₁.N_ge hu hz hp) (by positivity))


def upperCost (p : Pattern k d) (C h : ℝ) :=
  2 * (p.highBound + p.sizeBound C * Real.exp h)

lemma upperCost_nonneg (p : Pattern k d) (hC : 0 < C) (h : ℝ) : 0 ≤ p.upperCost C h := by
  have := p.highBound_nonneg
  have := p.sizeBound_nonneg hC
  unfold upperCost
  positivity

private lemma large_one (hM : p.RegularAt C M) (hN : 1 ≤ N) (hh : 1 ≤ h)
    (hMN : M ≤ h*N) (hb : M^4*Real.exp (-M/512) ≤ 1) (hu : 1 ≤ u) :
    ‖p.normalized M (N*u)‖ ≤ (p.highBound + p.sizeBound C * Real.exp h) * Real.exp (-u/512) := by
  have hn : 0 < N := by linarith
  have hu' : 0 < u := by linarith
  have hs := p.sizeBound_nonneg hM.C_pos
  have hc := p.highBound_nonneg
  rw [add_mul]
  rcases le_total u (256*h) with hle|hle
  · refine le_add_of_nonneg_of_le (by positivity) ((hM.size (mul_pos hn hu')).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hs (Real.one_le_exp_iff.mpr (by linarith))
  · have hT : 256*M ≤ N*u := by nlinarith [mul_le_mul_of_nonneg_left hle hn.le]
    have htu : u ≤ N*u := le_mul_of_one_le_left hu'.le hN
    refine le_add_of_le_of_nonneg ((hM.high_scaled (mul_pos hn hu')).trans ?_) (by positivity)
    calc
      _ ≤ p.highBound * M^4 * Real.exp (M-N*u/128) :=
        div_le_self (by positivity) (hu.trans htu)
      _ ≤ p.highBound * M^4 * Real.exp (-M/512 + -u/512) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hM.N_pos])) (by positivity)
      _ = (p.highBound * Real.exp (-u/512)) * (M^4 * Real.exp (-M/512)) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hb

lemma gap_bounds (p : Pattern k d) (hh : 1 ≤ h) (hk : 2*(n+1)+1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ u : ℝ, 0 < u →
      (u ≤ 1 → ‖p.scaledGap h N u‖ ≤ p.lowCost C h * u^n) ∧
      (1 ≤ u → ‖p.scaledGap h N u‖ ≤ p.upperCost C h * Real.exp (-u/512)) := by
  obtain ⟨C, hC, hreg⟩ := p.regularAt_eventually
  refine ⟨C, by linarith, ?_⟩
  have hh' : 0 < h := by linarith
  have htop : Tendsto (fun N : ℝ => h*N) atTop atTop := tendsto_id.const_mul_atTop hh'
  have hb := power_budget 4 (by norm_num : (0:ℝ)<512)
  filter_upwards [hreg, htop.eventually hreg, eventually_ge_atTop d, hb, htop.eventually hb,
    power_budget ((k+4)*(2*n)) (by norm_num : (0:ℝ)<2)] with N h₁ h₂ hd hb₁ hb₂ h₃
  intro u hu
  refine ⟨small_gap h₁ h₂ hd hh hk h₃ hu, fun hu' => ?_⟩
  have hNM := le_mul_of_one_le_left h₁.N_pos.le hh
  unfold scaledGap
  exact (norm_sub_le _ _).trans
    ((add_le_add (large_one h₁ h₁.N_ge hh hNM hb₁ hu')
      (large_one h₂ h₁.N_ge hh le_rfl hb₂ hu')).trans_eq (by unfold upperCost; ring))

end Pattern

end Inverse

end MMSE
