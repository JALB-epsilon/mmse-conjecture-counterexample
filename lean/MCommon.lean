import MRatios

/-! # Recovering the common gap, ratio and full short-pair curve -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

namespace Mixture
variable (P : Mixture ι)

lemma value_equal (ha : ∀ i, P.a i = d) (hr : ∀ i, |P.r i| = |r|) (s : ℝ) :
    P.value s = (∑' i, P.w i)*transform d r s := by
  rw [value,←tsum_mul_right]
  apply tsum_congr
  intro i
  rw [ha]
  rcases abs_eq_abs.mp (hr i) with h|h <;> simp [h,transform,spec,wave,neg_mul]

variable {P} {Q : Mixture κ}
theorem recover_common (hh : 0 < h) (hs : 0 < s) (hc : 0 ≤ C)
    (hb : ∀ n : ℕ, |P.value (s+h*n)-Q.value (s+h*n)| ≤ C*Real.exp (-h*T)^n)
    (hd : 0 < d) (ht : rate d < T) (hp : ∀ i, rate (P.a i) < T)
    (ha : ∀ j, Q.a j = d) (hr : ∀ j, |Q.r j| = |r|) :
    (∀ i, P.a i = d) ∧ (∀ i, |P.r i| = |r|) ∧
    (∑' i, P.w i) = (∑' j, Q.w j) ∧ ∀ s, P.value s = Q.value s := by
  have he : ∀ x < T, P.cumulative s x = Q.cumulative s x :=
    fun _ hx => recover_below hh hs hc hb hx
  have ha' : ∀ i, P.a i = d := by
    intro i
    obtain ⟨j,hj⟩ := match_length hs he i (hp i)
    exact hj.trans (ha j)
  have hw : (∑' i, P.w i) = (∑' j, Q.w j) := by
    rw [←weight_all ha',←weight_all ha]
    exact exact_weight hs he ht
  have hr' := recover_ratio (local_freq hs he ha' ha hd ht) hw hr
  refine ⟨ha',hr',hw,fun u => ?_⟩
  rw [P.value_equal ha' hr',Q.value_equal ha hr,hw]
end Mixture

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Edge
def common (μ : Measure ℝ) (d r : ℝ) :=
  (∀ e : Edge μ d, gap e = d) ∧ (∀ e : Edge μ d, |ratio e| = |r|)

def weight (μ : Measure ℝ) (d : ℝ) := ∑' e : Edge μ d, w e

namespace Spaced
variable (H : Spaced μ d) (hd : 0 < d)
def mix : Mixture (Edge μ d) where
  a := gap
  w e := gap e*w e
  r := ratio
  a_pos := gap_pos
  w_pos e := mul_pos (gap_pos e) (w_pos e H hd)
  summable := ((H.weights hd).mul_left (2*d)).of_nonneg_of_le
    (fun e => mul_nonneg (gap_pos e).le (w_pos e H hd).le)
    (fun e => mul_le_mul_of_nonneg_right (short e).le (w_pos e H hd).le)

include H hd

lemma mix_value (hi : Integrable (fun x : ℝ => x^2) μ) (hs : 0 < s) :
    (H.mix hd).value s = shortMM μ d s := by
  rw [←(H.terms hd hi s).tsum_eq]
  exact tsum_congr fun e => (H.pair_transform hd hs e).symm

lemma mix_weight (h : ∀ e : Edge μ d, gap e = d) :
    (∑' e, (H.mix hd).w e) = d*weight μ d := by
  rw [weight,←tsum_mul_left]
  exact tsum_congr fun i => by change gap i*w i = _;rw [h]

lemma weight_pos (e : Edge μ d) : 0 < weight μ d :=
  (w_pos e H hd).trans_le ((H.weights hd).le_tsum e (fun j _ => (w_pos j H hd).le))
end Spaced


end MMSE
