import MJump

/-! # Identification of every short gap including accumulation points -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

namespace Mixture
variable (P : Mixture ι)

def weightAt (x : ℝ) := ∑' i, if x = rate (P.a i) then P.w i else 0

lemma sum_at (x : ℝ) : Summable (fun i => if x = rate (P.a i) then P.w i else 0) := by
  apply P.summable.of_nonneg_of_le
  · intro i
    split_ifs
    · exact (P.w_pos i).le
    exact le_rfl
  intro i
  split_ifs
  · exact le_rfl
  exact (P.w_pos i).le

lemma weight_pos (i : ι) : 0 < P.weightAt (rate (P.a i)) := by
  refine lt_of_lt_of_le ?_ ((P.sum_at _).le_tsum i (fun j _ => ?_))
  · simpa using P.w_pos i
  split_ifs
  · exact (P.w_pos j).le
  exact le_rfl

lemma sum_partial (hs : 0 < s) (x : ℝ) :
    Summable (fun i => P.w i*partialSpec (P.a i) (P.r i) s x) :=
  P.weighted fun _ => partial_bound hs _ _ _

lemma threshold_limit (hs : 0 < s) (x : ℝ) :
    Tendsto (fun t => t⁻¹*(P.cumulative s (x+t^2/2)-P.cumulative s x))
      (𝓝[>] 0) (𝓝 (P.weightAt x*peak s x)) := by
  have hu : Tendsto (fun t => ∑' i, P.w i*jump (P.a i) (P.r i) s x t)
      (𝓝[>] 0) (𝓝 (∑' i, P.w i*(if x = rate (P.a i) then peak s x else 0))) := by
    apply tendsto_tsum_of_dominated_convergence (P.summable.mul_right (2*kappa 0))
      (fun i => (jump_limit (P.a i) (P.r i) s x).const_mul (P.w i))
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro i
    rw [norm_mul,Real.norm_eq_abs (P.w i),abs_of_pos (P.w_pos i)]
    exact mul_le_mul_of_nonneg_left (jump_bound hs ht _ _ _) (P.w_pos i).le
  have hh (t : ℝ) :
      (∑' i, P.w i*jump (P.a i) (P.r i) s x t) =
      t⁻¹*(P.cumulative s (x+t^2/2)-P.cumulative s x) := by
    rw [cumulative,cumulative,←(P.sum_partial hs _).tsum_sub (P.sum_partial hs _),←tsum_mul_left]
    apply tsum_congr
    intro i
    unfold jump
    ring
  have he : (∑' i, P.w i*(if x = rate (P.a i) then peak s x else 0)) =
      P.weightAt x*peak s x := by
    rw [weightAt,←tsum_mul_right]
    apply tsum_congr
    intro i
    split_ifs <;> simp
  simpa only [hh,he] using hu

variable {P} {Q : Mixture κ}
theorem exact_weight (hs : 0 < s) (he : ∀ x < T, P.cumulative s x = Q.cumulative s x)
    (hx : x < T) : P.weightAt x = Q.weightAt x := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), x+t^2/2 < T := by
    have hh : Continuous (fun t : ℝ => x+t^2/2) := by fun_prop
    exact (hh.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
      (gt_mem_nhds (by simpa using hx))
  apply mul_right_cancel₀ (peak_pos s x).ne'
  refine tendsto_nhds_unique ((P.threshold_limit hs x).congr' ?_) (Q.threshold_limit hs x)
  filter_upwards [ht] with t h
  rw [he _ h,he _ hx]

theorem match_length (hs : 0 < s) (he : ∀ x < T, P.cumulative s x = Q.cumulative s x)
    (i : ι) (hi : rate (P.a i) < T) : ∃ j : κ, P.a i = Q.a j := by
  have hp := P.weight_pos i
  rw [exact_weight hs he hi] at hp
  by_contra! hn
  have hz : Q.weightAt (rate (P.a i)) = 0 := by
    have hne (j : κ) : rate (P.a i) ≠ rate (Q.a j) := by
      intro h
      apply hn j
      unfold rate at h
      nlinarith [P.a_pos i,Q.a_pos j]
    simp [weightAt,hne]
  exact hp.ne' hz

lemma weight_all (ha : ∀ i, P.a i = d) :
    P.weightAt (rate d) = ∑' i, P.w i := by simp [weightAt,ha]
end Mixture


end MMSE
