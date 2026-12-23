import UALogistic
import UBHigh
import UTGaussian
import UJApprox
import UQuadrature
import HBFinite
import HXIntervals

/-! # Lemmas 4.3, 6.3, 6.4 and Proposition 9.3 as stated in the article

The library proves the parts of these statements in separate declarations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
namespace MMSE.Journal
open Inverse Inverse.GaussianWindow

/-- Lemma 4.3. The measures `P_N` and `Q_N` are `p.left N` and `p.right N`, and `q_N` is
`tiny p.base N`. -/
theorem replacement {k : ℕ} {d : ℝ} (p : Pattern k d) :
    ∃ c > 0, ∃ K : ℝ, ∀ᶠ N : ℝ in atTop,
      (∀ s : ℂ, p.insertGain N s = (p.left N).B s - p.base.B s) ∧
      (∀ s : ℂ, 0 < s.re → s.re ≤ 3/2*N → |s.im| ≤ c*s.re →
        AnalyticAt ℂ (p.insertGain N) s ∧ AnalyticAt ℂ (p.modelGain N) s ∧
        AnalyticAt ℂ (p.ordinaryGain N) s ∧
        (∀ y : ℝ, ‖(p.left N).m s y‖ ≤ K ∧ ‖(p.right N).m s y‖ ≤ K) ∧
        ‖p.insertGain N s - p.modelGain N s‖ ≤ K * Inverse.tiny p.base N * ‖s‖ * Real.exp (-s.re)) ∧
      ∀ t : ℝ, 0 < t →
        ‖p.insertGain N t - p.modelGain N t‖ ≤ K * Inverse.tiny p.base N * t * Real.exp (-t) := by
  obtain ⟨C, hC, hr⟩ := p.regularAt_eventually
  have hl : 0 < Real.log C := Real.log_pos (by linarith)
  have hd : 0 < d := by linarith [p.radius]
  have g₁ := p.gainCost_nonneg (show 0 ≤ 4*C+1 by linarith)
  have g₂ := p.gainCost_nonneg (zero_le_one)
  have g₃ : 0 ≤ (4*C+1)*d := by positivity
  refine ⟨π / (C + 10*Real.log C), by positivity,
    p.gainCost (4*C+1) + p.gainCost 1 + (4*C+1)*d, ?_⟩
  filter_upwards [hr, eventually_gt_atTop (0:ℝ)] with N h hN
  have hq : 0 < Inverse.tiny p.base N := p.tiny_pos N
  refine ⟨fun s => by rw [Pattern.insertGain, h.inserted], fun s hs ht ha => ?_, fun t ht => ?_⟩
  · have hS : Sector C s := ⟨hC, hs, ha⟩
    have ht' : s.re < 7*N/4 := by linarith
    have hn : Real.exp (-N/8) ≤ 1/2 := by nlinarith [h.small, Real.exp_pos (-N/8)]
    refine ⟨p.insertGain_analytic h.base h.small hS ht',
      analyticAt_const.mul (Mellin.logistic_analytic hn hs ht'),
      (h.base.B_analytic hS).sub (h.right.B_analytic hS), fun y => ⟨?_, ?_⟩, ?_⟩
    · exact ((h.full_guard hS ht').m_support hd.le h.left_bound y).trans (by linarith)
    · refine ((h.right.guarded hS).m_support hd.le h.right_bound y).trans ?_
      nlinarith
    · refine (p.model_error h.base h.small hS ht').trans ?_
      gcongr
      linarith
  · refine (p.model_error_real N ht).trans ?_
    gcongr
    linarith

private lemma cell_density (b j x : ℝ) :
    cell b j x = ((∫ t in Ioc j (j+1), GaussianWindow.density b x t : ℝ) : ℂ) := by
  unfold cell
  simp_rw [kernel_real]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by linarith)]

private lemma sum_cells (J : ℕ) (b x : ℝ) :
    ∑ i ∈ Finset.range (2*J+1), cell b ((i:ℝ)-J) x =
      ((∫ t in Ioc (-(J:ℝ)) (J+1), GaussianWindow.density b x t : ℝ) : ℂ) := by
  let a := fun i : ℕ => (i:ℝ)-J
  have ha (i : ℕ) : a (i+1) = a i + 1 := by unfold a; push_cast; ring
  have hs := intervalIntegral.sum_integral_adjacent_intervals (n := 2*J+1)
    (f := kernel b x) (μ := volume) (a := a)
    (fun _ _ => (kernel_continuous b x).intervalIntegrable _ _)
  rw [show a 0 = -(J:ℝ) by simp [a], show a (2*J+1) = (J:ℝ)+1 by unfold a; push_cast; ring] at hs
  simp_rw [ha, kernel_real] at hs
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le
    (by linarith [Nat.cast_nonneg (α := ℝ) J])] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cell
  simp_rw [kernel_real]
  rfl

/-- Lemma 6.3. With `J = ⌊60000 L²⌋` the index `i` corresponds to the integer `j = i - J`, so that `j`
runs through all integers with `|j| ≤ J`. The function `cell (precision L) j` is `χ_j`. -/
theorem partition : ∀ᶠ L : ℝ in atTop,
    let J := ⌊60000*L^2⌋₊
    let χ := fun i : ℕ => cell (precision L) ((i:ℝ)-J)
    (∀ i z, AnalyticAt ℂ (χ i) z) ∧
    (∀ i, ∀ x : ℝ, ∃ r : ℝ, 0 ≤ r ∧ χ i x = r) ∧
    (∀ x : ℝ, ∃ r : ℝ, ∑ i ∈ Finset.range (2*J+1), χ i x = r ∧ r ≤ 1 ∧
      (|x| ≤ 30000*L^2 → 1 - r ≤ Real.exp (-3000*L))) ∧
    (∀ i : ℕ, ∀ z : ℂ, |z.im| ≤ 100000 → ‖χ i z‖ ≤ Real.exp (2100*L)) ∧
    ∀ i : ℕ, ∀ z : ℂ, |z.im| ≤ 100000 → 199998 ≤ |z.re-((i:ℝ)-J)| →
      ‖χ i z‖ ≤ Real.exp (-5800*L) := by
  filter_upwards [eventually_ge_atTop (3:ℝ)] with L hL
  intro J χ
  have hb := precision_pos (show 0 < L by linarith)
  refine ⟨fun i z => cell_analytic hb _ z, fun i x => ⟨_, ?_, cell_density _ _ x⟩,
    fun x => ⟨_, sum_cells J _ x, density_subprob hb x _, fun hx => ?_⟩,
    fun i z hz => rect_le (by linarith) hz _, fun i z hz he => edge_le (by linarith) hz he⟩
  · exact setIntegral_nonneg measurableSet_Ioc fun _ _ => density_nonneg _ _ _
  · refine density_missing (by linarith) measurableSet_Ioc fun t ht => ?_
    have hJ : 60000*L^2 < (J:ℝ) + 1 := Nat.lt_floor_add_one _
    have ht' : (J:ℝ) ≤ |t| := by
      by_contra! hn
      exact ht ⟨(abs_lt.mp hn).1, by linarith [(abs_lt.mp hn).2]⟩
    have hu := abs_add_le (t-x) x
    rw [sub_add_cancel] at hu
    nlinarith

/-- Lemma 6.4 without the hypothesis on the quadrature rule. -/
theorem local_approximation : ∀ᶠ L : ℝ in atTop, LocalApprox L :=
  (local_approx.and local_quadrature).mono fun _ h => h.1 h.2

/-- Proposition 9.3 without the hypotheses on the integrals. -/
theorem finite_expandable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ.support.Finite) :
    Horizon.Expand (mmse μ) :=
  Horizon.finite_expand hμ Horizon.halves Horizon.tails

#print axioms replacement
#print axioms partition
#print axioms local_approximation
#print axioms finite_expandable
end MMSE.Journal
