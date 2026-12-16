import MFrequency

/-! # Recovering one unordered likelihood ratio by two cosine tests -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

namespace Mixture
variable (P : Mixture ι)

lemma square_sum (t c : ℝ) :
    HasSum (fun i => P.w i*(Real.cos (P.r i*t)-c)^2)
      (P.oscillation (2*t)*(1/2)+P.oscillation t*(-2*c)+(∑' i, P.w i)*(1/2+c^2)) := by
  have hs := ((((P.oscillation_sum (2*t)).hasSum.mul_right (1/2)).add
    ((P.oscillation_sum t).hasSum.mul_right (-2*c))).add (P.summable.hasSum.mul_right (1/2+c^2)))
  convert hs using 1
  ext i
  simp only [show P.r i*(2*t) = 2*(P.r i*t) by ring,Real.cos_two_mul]
  ring

lemma concentrated {t c : ℝ} (h1 : P.oscillation t = (∑' i, P.w i)*c)
    (h2 : P.oscillation (2*t) = (∑' i, P.w i)*(2*c^2-1)) (i : ι) :
    Real.cos (P.r i*t) = c := by
  have hs := P.square_sum t c
  rw [h1,h2] at hs
  have h0 : 0 ≤ (fun j => P.w j*(Real.cos (P.r j*t)-c)^2) :=
    fun j => mul_nonneg (P.w_pos j).le (sq_nonneg _)
  have hl := hs.summable.le_tsum i (fun j _ => h0 j)
  rw [hs.tsum_eq] at hl
  by_contra he
  have hp := mul_pos (P.w_pos i) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
  linarith

lemma same_abs_of_cos {a b : ℝ}
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.cos (a*t) = Real.cos (b*t)) : |a| = |b| := by
  have hn (c : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), |c| *t < π := by
    have hc : Continuous (fun t => |c| *t) := by fun_prop
    exact (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  obtain ⟨t,h1,h2,h3,h4⟩ := (he.and ((hn a).and ((hn b).and self_mem_nhdsWithin))).exists
  have ht : 0 < t := h4
  apply mul_right_cancel₀ ht.ne'
  apply Real.strictAntiOn_cos.injOn ⟨by positivity,h2.le⟩ ⟨by positivity,h3.le⟩
  simpa only [abs_mul,abs_of_pos ht] using
    (show Real.cos |a*t| = Real.cos |b*t| by simpa only [Real.cos_abs] using h1)

lemma oscillation_const (hr : ∀ i, |P.r i| = |r|) (t : ℝ) :
    P.oscillation t = (∑' i, P.w i)*Real.cos (r*t) := by
  rw [oscillation,←tsum_mul_right]
  apply tsum_congr
  intro i
  rcases abs_eq_abs.mp (hr i) with h|h <;> simp [h,neg_mul]

variable {P} {Q : Mixture κ}
lemma recover_ratio (he : ∀ᶠ t in 𝓝[>] (0:ℝ), P.oscillation t = Q.oscillation t)
    (hw : (∑' i, P.w i) = ∑' j, Q.w j) (hr : ∀ j, |Q.r j| = |r|) (i : ι) :
    |P.r i| = |r| := by
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hd : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 (2*0)) :=
        (show Continuous (fun t : ℝ => 2*t) by fun_prop).continuousWithinAt
      simpa using hd
    filter_upwards [self_mem_nhdsWithin] with t h using mul_pos (by norm_num : (0:ℝ) < 2) h
  apply same_abs_of_cos
  filter_upwards [he,ht.eventually he] with t h1 h2
  apply P.concentrated _ _ i
  · rw [h1,Q.oscillation_const hr,hw]
  rw [h2,Q.oscillation_const hr,hw,show r*(2*t) = 2*(r*t) by ring,Real.cos_two_mul]

end Mixture


end MMSE
