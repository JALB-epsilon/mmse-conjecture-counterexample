import NMBase
import MMinimum
import VHIdentity

/-! # Lower bound from revealing the component of a Gaussian mixture -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw

private lemma gaussian_lower (x : ℝ) (b : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    1 - (1 + s*b)⁻¹ ≤ s * mmse (gaussianReal x b) s := by
  have he : gaussianReal x b = Heat.smooth (Measure.dirac x) b := by
    rw [Heat.smooth,Measure.dirac_conv,gaussianReal_map_const_add,zero_add]
  have hi : Integrable (fun y : ℝ => y^2) (Measure.dirac x) := integrable_dirac enorm_lt_top
  rw [he,Heat.mmse_smooth hi _ hs]
  calc
    _ = s * ((b:ℝ)/(1+s*b)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (mmse_nonneg _ _) (sq_nonneg _))) hs

private lemma gaussian_limit (w : ℝ) (b : ℝ≥0) :
    Tendsto (fun s : ℝ => w * (1 - (1 + s*b)⁻¹)) atTop (𝓝 (if b = 0 then 0 else w)) := by
  by_cases hb : b = 0
  · simp [hb]
  rw [if_neg hb]
  have ht : Tendsto (fun s : ℝ => 1 + s*b) atTop atTop := by
    have h := tendsto_id.atTop_mul_const (NNReal.coe_pos.mpr (pos_of_ne_zero hb))
    exact tendsto_atTop_mono (fun s => le_add_of_nonneg_left zero_le_one) h
  simpa using ((tendsto_const_nhds (x:=w)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp ht)))

namespace Mix

variable {n : ℕ} (A : Mix n)

lemma oracle (s : ℝ) :
    (∑ i, A.w i * mmse (gaussianReal (A.x i) (A.b i)) s) ≤ mmse A.law s := by
  have hi (i : Fin n) : Integrable (fun x : ℝ => x^2) (gaussianReal (A.x i) (A.b i)) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  let F (i : Fin n) (y : ℝ) := A.w i * risk (gaussianReal (A.x i) (A.b i)) s y
  have hf (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) :=
    (risk_int (hi i) s).const_mul _
  calc
    _ = ∫ y, ∑ i, F i y := by
      rw [integral_finset_sum _ hf]
      exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    _ ≤ _ := by
      apply integral_mono (integrable_finset_sum _ hf) (risk_int A.second s)
      intro y
      change (∑ i, F i y) ≤ ∫ x, K s x y*(x-average A.law s y)^2 ∂A.law
      rw [A.integral (cost_int A.second s y _)]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (minimum (hi i) s y _) (A.pos i).le

theorem dimension_lower (r : ℝ) (hr : r < ∑ i, if A.b i = 0 then 0 else A.w i) :
    ∀ᶠ s : ℝ in atTop, r < s * mmse A.law s := by
  have ht : Tendsto (fun s : ℝ => ∑ i, A.w i * (1 - (1 + s*A.b i)⁻¹)) atTop
      (𝓝 (∑ i, if A.b i = 0 then 0 else A.w i)) :=
    tendsto_finset_sum Finset.univ fun i _ => gaussian_limit (A.w i) (A.b i)
  filter_upwards [eventually_ge_atTop (0:ℝ),ht.eventually (lt_mem_nhds hr)] with s hs hr'
  refine hr'.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left (A.oracle s) hs))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (gaussian_lower (A.x i) (A.b i) hs) (A.pos i).le).trans_eq
      (mul_left_comm _ _ _)

end Mix

end MMSE.SamplingLaw
