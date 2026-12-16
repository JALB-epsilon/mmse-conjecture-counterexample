import ZPRecurrence

/-! # Taylor coefficients of the primitive recursion -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

variable {f g : ℂ → ℂ} {w : ℂ} {j : ℕ}

lemma coeff_deriv (f : ℂ → ℂ) (w : ℂ) (j : ℕ) :
    ((j:ℂ)+1) * coeff f w (j+1) = coeff (deriv f) w j := by
  rw [coeff, coeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hn : (j:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

lemma coeff_add (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w) (j : ℕ) :
    coeff (fun z => f z + g z) w j = coeff f w j + coeff g w j := by
  simp only [coeff, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, mul_add]

private lemma iterated_mul_id (j : ℕ) (hf : AnalyticAt ℂ f w) :
    iteratedDeriv (j+1) (fun z => z * f z) w =
      w * iteratedDeriv (j+1) f w + ((j:ℂ) + 1) * iteratedDeriv j f w := by
  have heq (f : ℂ → ℂ) (hf : AnalyticAt ℂ f w) : deriv (fun z => z * f z) =ᶠ[𝓝 w] fun z => f z + z * deriv f z := by
    filter_upwards [hf.eventually_analyticAt] with z hz
    rw [deriv_fun_mul (hasDerivAt_id' z).differentiableAt hz.differentiableAt]
    simp
  induction j generalizing f with
  | zero => simpa [add_comm,iteratedDeriv_succ] using (heq f hf).eq_of_nhds
  | succ j ih =>
    have hg : AnalyticAt ℂ (fun z => z * deriv f z) w := analyticAt_id.mul hf.deriv
    rw [iteratedDeriv_succ', (heq f hf).iteratedDeriv_eq, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,
      ih hf.deriv, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    push_cast
    ring

lemma coeff_mul_id (hf : AnalyticAt ℂ f w) (j : ℕ) :
    coeff (fun z => z * f z) w (j+1) = w * coeff f w (j+1) + coeff f w j := by
  simp only [coeff, iterated_mul_id j hf, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (j:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

variable {F : ℂ → ℂ → ℂ} {U : Set ℂ} {n : ℕ}

lemma Region.coeff_step (H : Region F U) (hw : w ∈ U) (hr : Regular F n) (j : ℕ) :
    ((j:ℂ)+1) * coeff (prim F n) w (j+1) =
      coeff (layer F n) w j + coeff (fun z => z * prim F (n+1) z) w j := by
  rw [coeff_deriv, funext hr.deriv_eq]
  exact coeff_add (layer_analytic (H.analytic _ hw) _)
    (analyticAt_id.mul (H.prim_analytic hw _)) j

/-- The factor N^min(j,N) bounds the loss through order N. For j ≥ N the denominator
j+1 in the Taylor recursion dominates this loss. -/
private def growth (N : ℕ) (E : ℝ) (j : ℕ) := E^j * (N:ℝ)^min j N

private lemma growth_mono {N : ℕ} {E : ℝ} (hN : 1 ≤ (N:ℝ)) (hE : 1 ≤ E) (j : ℕ) :
    growth N E j ≤ growth N E (j+1) := by
  have hE' : 0 ≤ E := zero_le_one.trans hE
  exact mul_le_mul (pow_le_pow_right₀ hE (Nat.le_succ _))
    (pow_le_pow_right₀ hN (min_le_min_right N (Nat.le_succ _))) (by positivity) (by positivity)

private lemma growth_step {N : ℕ} {E D : ℝ}
    (hN : 1 ≤ (N:ℝ)) (hE : 1 ≤ E) (hD : D ≤ N) (j : ℕ) :
    D * growth N E j ≤ ((j:ℝ)+1) * growth N E (j+1) := by
  have hE' : 0 ≤ E := zero_le_one.trans hE
  have hg : 0 ≤ growth N E j := by unfold growth; positivity
  rcases lt_or_ge j N with hj | hj
  · refine (mul_le_mul_of_nonneg_right hD hg).trans ?_
    unfold growth
    rw [min_eq_left hj.le, min_eq_left hj, pow_succ (N:ℝ), ← mul_assoc ((j:ℝ)+1)]
    calc
      _ = 1 * E^j * ((N:ℝ)^j * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by simp) (pow_le_pow_right₀ hE (Nat.le_succ _)) (by positivity)
          (by positivity)) (by positivity)
  · have h : D ≤ (j:ℝ)+1 := hD.trans (by exact_mod_cast Nat.le_succ_of_le hj)
    exact mul_le_mul h (growth_mono hN hE j) hg (by positivity)

variable {N : ℕ} {d B C : ℝ}

private lemma coeff_growth (H : Region F U) (hU : closedBall w d ⊆ U)
    (hr : ∀ n, Regular F n) (hd : 0 < d) (hd' : d ≤ 1) (hB : 0 < B) (hC : 0 < C)
    (hN : 1 + (‖w‖ + 1) * B ≤ (N:ℝ))
    (hw : ∀ n : ℕ, ‖prim F n w‖ ≤ C * B^n)
    (hk : ∀ n : ℕ, ∀ z ∈ closedBall w d, ‖layer F n z‖ ≤ C * B^n) (j : ℕ) :
    ∀ n : ℕ, ‖coeff (prim F n) w j‖ ≤ C * B^n * growth N d⁻¹ j ∧
      ‖coeff (fun z => z * prim F n z) w j‖ ≤ (‖w‖ + 1) * (C * B^n * growth N d⁻¹ j) := by
  have hN' : 1 ≤ (N:ℝ) := (le_add_of_nonneg_right (by positivity)).trans hN
  have hE := (one_le_inv₀ hd).mpr hd'
  have hwu := hU (mem_closedBall_self hd.le)
  induction j with
  | zero =>
    intro n
    simp only [coeff_zero,growth,pow_zero,Nat.zero_min,mul_one,norm_mul]
    exact ⟨hw n, mul_le_mul (by simp) (hw n) (norm_nonneg _) (by positivity)⟩
  | succ j ih =>
    intro n
    have hK : ‖coeff (layer F n) w j‖ ≤ C * B^n * growth N d⁻¹ j := by
      have hk' : DifferentiableOn ℂ (layer F n) (closedBall w d) :=
        fun z hz => (layer_analytic (H.analytic z (hU hz)) n).differentiableAt.differentiableWithinAt
      refine (coeff_bound hd hk' (hk n) j).trans ?_
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN')) (by positivity)
    have hA : ‖coeff (prim F n) w (j+1)‖ ≤ C * B^n * growth N d⁻¹ (j+1) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
      have he : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by simpa using Complex.norm_natCast (j+1)
      calc
        _ = ‖((j:ℂ)+1) * coeff (prim F n) w (j+1)‖ := by rw [norm_mul, he]
        _ ≤ C * B^n * growth N d⁻¹ j +
            (‖w‖ + 1) * (C * B^(n+1) * growth N d⁻¹ j) := by
          rw [H.coeff_step hwu (hr n)]
          exact (norm_add_le _ _).trans (add_le_add hK (ih (n+1)).2)
        _ = C * B^n * ((1 + (‖w‖ + 1) * B) * growth N d⁻¹ j) := by ring
        _ ≤ C * B^n * (((j:ℝ)+1) * growth N d⁻¹ (j+1)) :=
          mul_le_mul_of_nonneg_left (growth_step hN' hE hN j) (by positivity)
        _ = _ := by ring
    refine ⟨hA, ?_⟩
    rw [coeff_mul_id (H.prim_analytic hwu _), add_mul, one_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
      ((ih n).1.trans (mul_le_mul_of_nonneg_left (growth_mono hN' hE j) (by positivity)))

/-- The radius of propagation is independent of the growth rate B. -/
lemma Region.grow (H : Region F U) (hU : closedBall w d ⊆ U)
    (hr : ∀ n, Regular F n) (hd : 0 < d) (hd' : d ≤ 1) (hB : 0 < B) (hC : 0 < C)
    (hw : ∀ n : ℕ, ‖prim F n w‖ ≤ C * B^n)
    (hk : ∀ n : ℕ, ∀ z ∈ closedBall w d, ‖layer F n z‖ ≤ C * B^n) :
    ∃ D > 0, ∀ z ∈ closedBall w (d/2), ∀ n : ℕ, ‖prim F n z‖ ≤ D * B^n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 + (‖w‖ + 1) * B)
  have hN' : 1 ≤ (N:ℝ) := (le_add_of_nonneg_right (by positivity)).trans hN.le
  have hpos : 0 < (N:ℝ) := zero_lt_one.trans_le hN'
  refine ⟨C * (N:ℝ)^N * 2, by positivity, fun z hz n => ?_⟩
  have hz' : z ∈ ball w d := closedBall_subset_ball (half_lt_self hd) hz
  have hsum := coeff_sum ((H.prim_diff n).mono hU) hz'
  have hg := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_left (C * B^n * (N:ℝ)^N)
  rw [show (1 - (1/2:ℝ))⁻¹ = 2 by norm_num,
    show C * B^n * (N:ℝ)^N * 2 = C * (N:ℝ)^N * 2 * B^n by ring] at hg
  refine hsum.norm_le_of_bounded hg (fun j => ?_)
  have hA := (coeff_growth H hU hr hd hd' hB hC hN.le hw hk j n).1
  unfold growth at hA
  rw [norm_mul,norm_pow]
  calc
    _ ≤ C * B^n * (d⁻¹^j * (N:ℝ)^min j N) * (d/2)^j :=
      mul_le_mul hA (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hz) j)
        (by positivity) (by positivity)
    _ = C * B^n * (N:ℝ)^min j N * (d⁻¹ * (d/2))^j := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [show d⁻¹ * (d/2) = 1/2 by field_simp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN' (min_le_right _ _)) (by positivity))
        (by positivity)

end Primitive

end Low

end MMSE
