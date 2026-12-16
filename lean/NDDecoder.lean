import MMinimum
import VHChannel

/-! # Estimating the Gaussian noise near a finite family of sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Decoder

variable (S : Finset ℝ) (R s : ℝ)

/-- Return the residual for each site that lies in a fixed window in observation
coordinates. For a given input and noise value at most one window contributes
at sufficiently high signal levels. -/
def predict (y : ℝ) : ℝ :=
  ∑ a ∈ S, if |y-√s*a| ≤ R then y-√s*a else 0

def loss (p : ℝ × ℝ) : ℝ := (p.2 - predict S R s (√s*p.1+p.2))^2

def clipped (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ S then (if |p.2| ≤ R then 0 else p.2^2) else p.2^2

def finalLoss (p : ℝ × ℝ) : ℝ := if p.1 ∈ S then 0 else p.2^2

lemma predict_meas : Measurable (predict S R s) := by
  apply Finset.measurable_fun_sum
  intro a _
  apply Measurable.ite
  · exact measurableSet_le (by fun_prop) measurable_const
  · fun_prop
  · exact measurable_const

lemma loss_meas : Measurable (loss S R s) :=
  (measurable_snd.sub ((predict_meas S R s).comp (by fun_prop))).pow_const 2

lemma clipped_meas : Measurable (clipped S R) := by
  apply Measurable.ite (measurable_fst S.measurableSet)
  · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  · fun_prop

lemma finalLoss_meas : Measurable (finalLoss S) :=
  Measurable.ite (measurable_fst S.measurableSet) measurable_const (by fun_prop)

lemma predict_bound {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    |predict S R s y| ≤ S.card * R := by
  unfold predict
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h
  · exact h
  · simpa using hR

lemma loss_bound {R : ℝ} (hR : 0 ≤ R) (p : ℝ × ℝ) :
    ‖loss S R s p‖ ≤ 2*p.2^2 + 2*(S.card*R)^2 := by
  have hb := pow_le_pow_left₀ (abs_nonneg _) (predict_bound S s hR (√s*p.1+p.2)) 2
  rw [sq_abs] at hb
  rw [loss,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  linarith [sq_nonneg (p.2 + predict S R s (√s*p.1+p.2))]

lemma clipped_bound (p : ℝ × ℝ) : ‖clipped S R p‖ ≤ p.2^2 := by
  rw [clipped,Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_nonneg (sq_nonneg p.2),sq_nonneg]

lemma finalLoss_bound (p : ℝ × ℝ) : ‖finalLoss S p‖ ≤ p.2^2 := by
  rw [finalLoss,Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_nonneg (sq_nonneg p.2),sq_nonneg]

lemma predict_eventually (x z : ℝ) :
    ∀ᶠ s : ℝ in atTop, predict S R s (√s*x+z) =
      if x ∈ S then (if |z| ≤ R then z else 0) else 0 := by
  have ht : ∀ᶠ s : ℝ in atTop, ∀ a ∈ S,
      (if |√s*x + z - √s*a| ≤ R then √s*x + z - √s*a else 0) =
      if x = a then (if |z| ≤ R then z else 0) else 0 := by
    apply Finset.eventually_all S |>.mpr
    intro a _
    by_cases ha : x = a
    · subst a
      simp
    have hd : 0 < |x-a| := abs_pos.mpr (sub_ne_zero.mpr ha)
    have hh := Real.tendsto_sqrt_atTop.atTop_mul_const hd
    filter_upwards [hh.eventually (eventually_gt_atTop (R + |z|))] with s hs
    have hv : √s * |x-a| ≤ |√s*x + z - √s*a| + |z| := by
      rw [show √s * |x-a| = |√s*(x-a)| by rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg s)]]
      rw [show √s*(x-a) = √s*x + z - √s*a - z by ring]
      exact abs_sub _ _
    exact (if_neg (by linarith : ¬ |√s*x + z - √s*a| ≤ R)).trans (if_neg ha).symm
  filter_upwards [ht] with s hs
  exact (Finset.sum_congr rfl hs).trans (Finset.sum_ite_eq S x
    (fun _ => if |z| ≤ R then z else 0))

lemma loss_limit (p : ℝ × ℝ) :
    Tendsto (fun s => loss S R s p) atTop (𝓝 (clipped S R p)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [predict_eventually S R p.1 p.2] with s hs
  rw [loss,hs,clipped]
  split_ifs <;> simp

lemma clipped_limit (p : ℝ × ℝ) :
    Tendsto (fun R => clipped S R p) atTop (𝓝 (finalLoss S p)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop |p.2|] with R hR
  simp only [clipped,finalLoss,if_pos hR]

end MMSE.SamplingLaw.Decoder
