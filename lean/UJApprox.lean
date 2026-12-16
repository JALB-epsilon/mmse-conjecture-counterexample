import UJWeights

/-! # Finite exponential approximation on a long frequency interval -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse
open Complex (I)

namespace Local

variable {j ω L : ℝ} {f : ℂ → ℂ} {n : ℕ}

lemma absorb (hL : 10^11 ≤ L) : 3000000*L ≤ Real.exp (2/100*L) := by
  have hp : 0 < L := by linarith
  have he : L/100 ≤ Real.exp (L/100) := by linarith [Real.add_one_le_exp (L/100)]
  rw [show 2/100*L = L/100 + L/100 by ring,Real.exp_add]
  refine le_trans ?_ (mul_le_mul he he (by positivity) (Real.exp_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right hL hp.le]

lemma Rule.count (q : Rule L n) (hL : 10^11 ≤ L) : ((n+n:ℕ):ℝ) ≤ Real.exp (L/1000) := by
  have ht : 2 ≤ Real.exp (L/2000) := by linarith [Real.add_one_le_exp (L/2000)]
  rw [Nat.cast_add,← two_mul,show L/1000 = L/2000+L/2000 by ring,Real.exp_add]
  exact mul_le_mul ht q.size (by positivity) (Real.exp_nonneg _)

lemma Rule.mass (q : Rule L n) (hL : 10^11 ≤ L) (hf : LocalHyp L j f) :
    (∑ i, ‖q.weights f j i‖) ≤ Real.exp (-(95/100)*L) := by
  refine (q.weights_bound hf).trans ?_
  rw [show -(95/100)*L = 2/100*L + -(97/100)*L by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [absorb hL]) (Real.exp_nonneg _)

lemma error_rate (hL : 10^11 ≤ L) :
    Real.exp (-4100*L) + (400000*Real.exp (-4100*L) + 2*sideCost L) ≤
      Real.exp (-3000*L) := by
  have hl : 1 ≤ L := by linarith
  have he : Real.exp (-6700*L) ≤ Real.exp (-4100*L) := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 3000000*L * Real.exp (-4100*L) := by
      unfold sideCost edgeCost
      linarith [Real.exp_nonneg (-4100*L),mul_le_mul_of_nonneg_right hl (Real.exp_nonneg (-4100*L))]
    _ ≤ Real.exp (2/100*L) * Real.exp (-4100*L) :=
      mul_le_mul_of_nonneg_right (absorb hL) (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith

lemma Rule.error (q : Rule L n) (hL : 10^11 ≤ L)
    (hf : LocalHyp L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖target f j 200000 ω - ∑ i, q.weights f j i * Complex.exp (-I*q.nodes i*ω)‖ ≤
      Real.exp (-3000*L) := by
  rw [q.sum_eq hf]
  exact (q.target_bound (by linarith) hf hw).trans (error_rate hL)

end Local

/-- The signed frequencies use both copies of the positive quadrature rule. -/
theorem local_approx_of_large {L : ℝ} (hL : 10^11 ≤ L) (hq : LocalQuadrature L) :
    LocalApprox L := by
  obtain ⟨n,⟨q⟩⟩ := Local.get_rule hq
  intro j f hf
  exact ⟨n+n,q.nodes,q.weights f j,q.count hL,q.nodes_bound,q.mass hL hf,
    fun _ hw => q.error hL hf hw⟩

theorem local_approx : ∀ᶠ L : ℝ in atTop, LocalQuadrature L → LocalApprox L :=
  (eventually_ge_atTop _).mono fun _ hL => local_approx_of_large hL

end MMSE.Inverse
