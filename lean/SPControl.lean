import SPSetup

/-! # Local exponential bounds under standard Gaussian measure -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Real ContDiff Topology
namespace MMSE.Sampling

variable {E : Type*} [NormedAddCommGroup E]

/-- A uniform local bound by an exponential of the absolute observation. -/
def ExpBound (U : Set E) (f : E → ℝ → ℝ) : Prop :=
  ∀ z ∈ U, ∃ a b : ℝ, ∀ᶠ w in 𝓝 z, ∀ y, ‖f w y‖ ≤ Real.exp (a + b * |y|)

namespace ExpBound

variable {U : Set E} {f g : E → ℝ → ℝ}

lemma add (hf : ExpBound U f) (hg : ExpBound U g) :
    ExpBound U (fun z y => f z y + g z y) := by
  intro z hz
  obtain ⟨a,b,ha⟩ := hf z hz
  obtain ⟨c,d,hc⟩ := hg z hz
  refine ⟨1 + max a c, max b d, ?_⟩
  filter_upwards [ha,hc] with w hw hw' y
  have h₁ : ‖f w y‖ ≤ Real.exp (max a c + max b d * |y|) :=
    (hw y).trans (Real.exp_le_exp.mpr (add_le_add (le_max_left ..)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))))
  have h₂ : ‖g w y‖ ≤ Real.exp (max a c + max b d * |y|) :=
    (hw' y).trans (Real.exp_le_exp.mpr (add_le_add (le_max_right ..)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))))
  refine (norm_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [add_assoc, Real.exp_add 1, ← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)

lemma mul (hf : ExpBound U f) (hg : ExpBound U g) :
    ExpBound U (fun z y => f z y * g z y) := by
  intro z hz
  obtain ⟨a,b,ha⟩ := hf z hz
  obtain ⟨c,d,hc⟩ := hg z hz
  refine ⟨a + c, b + d, ?_⟩
  filter_upwards [ha,hc] with w hw hw' y
  refine (norm_mul_le ..).trans ((mul_le_mul (hw y) (hw' y) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add, add_mul, add_add_add_comm]

lemma mono (hf : ExpBound U f) (ho : IsOpen U)
    (hg : ∀ z ∈ U, ∀ y, ‖g z y‖ ≤ ‖f z y‖) : ExpBound U g := by
  intro z hz
  obtain ⟨a,b,ha⟩ := hf z hz
  refine ⟨a,b,?_⟩
  filter_upwards [ha,ho.mem_nhds hz] with w hw hw' y
  exact (hg w hw' y).trans (hw y)

lemma coord (U : Set E) : ExpBound U (fun _ y => y) := by
  intro z _
  refine ⟨0,1,Eventually.of_forall fun _ y => ?_⟩
  simp only [Real.norm_eq_abs,zero_add,one_mul]
  linarith [Real.add_one_le_exp |y|]

private lemma eventual_bound {a : E → ℝ} {z : E} (ha : ContinuousAt a z) :
    ∀ᶠ w in 𝓝 z, |a w| < |a z| + 1 :=
  ha.abs.eventually_lt continuousAt_const (lt_add_one _)

lemma coeff [NormedSpace ℝ E] (ho : IsOpen U) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a U) :
    ExpBound U (fun z _ => a z) := by
  intro z hz
  refine ⟨|a z|+1,0,?_⟩
  filter_upwards [eventual_bound (ha.contDiffAt (ho.mem_nhds hz)).continuousAt] with w hw y
  simp only [Real.norm_eq_abs,zero_mul,add_zero]
  linarith [Real.add_one_le_exp (|a z|+1)]

lemma affine_exp [NormedSpace ℝ E] (ho : IsOpen U) {a b : E → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ExpBound U (fun z y => Real.exp (a z + b z * y)) := by
  intro z hz
  refine ⟨|a z|+1,|b z|+1,?_⟩
  filter_upwards [eventual_bound (ha.contDiffAt (ho.mem_nhds hz)).continuousAt,
    eventual_bound (hb.contDiffAt (ho.mem_nhds hz)).continuousAt] with w hw hw' y
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  refine add_le_add ((le_abs_self _).trans hw.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hw'.le (abs_nonneg _)

lemma dominates (hf : ExpBound U f) {z : E} (hz : z ∈ U) :
    ∃ B : ℝ → ℝ, Integrable B noise ∧ ∀ᶠ w in 𝓝 z, ∀ y, ‖f w y‖ ≤ B y := by
  obtain ⟨a,b,ha⟩ := hf z hz
  have h₁ : Integrable (fun y => Real.exp (b*y)) noise :=
    integrable_exp_mul_gaussianReal b
  have h₂ : Integrable (fun y => Real.exp (-b*y)) noise :=
    integrable_exp_mul_gaussianReal (-b)
  refine ⟨_, (h₁.add h₂).const_mul (Real.exp a), ?_⟩
  filter_upwards [ha] with w hw y
  refine (hw y).trans ?_
  simp only [Pi.add_apply,neg_mul,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_abs_le (b*y))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

end ExpBound
end MMSE.Sampling
