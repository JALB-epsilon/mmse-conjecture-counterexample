import UESetup

/-! # Cancellation against polynomials for a matched pair -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Inverse.Cloud

variable {P Q : Cloud} {a d d' : ℝ} {n : ℕ}

lemma variation_nonneg (P Q : Cloud) : 0 ≤ P.variation Q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma variation_le (P Q : Cloud) : P.variation Q ≤ P.total + Q.total := by
  have nn (H : Cloud) (u : ℝ) : 0 ≤ H.w u := by
    by_cases h : u ∈ H.S
    · exact (H.pos u h).le
    · exact (H.off u h).symm.le
  have hp : P.total = ∑ u ∈ P.S ∪ Q.S, P.w u :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => P.off u hu
  have hq : Q.total = ∑ u ∈ P.S ∪ Q.S, Q.w u :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => Q.off u hu
  rw [hp,hq,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  simpa only [abs_of_nonneg (nn P u),abs_of_nonneg (nn Q u)] using
    abs_sub (P.w u) (Q.w u)

lemma Matched.d_nonneg (h : P.Matched Q a d n) : 0 ≤ d := by
  obtain ⟨u,hu⟩ := P.nonempty
  exact (abs_nonneg _).trans (h.left u hu)

lemma Matched.mono (h : P.Matched Q a d n) (hd : d ≤ d') : P.Matched Q a d' n :=
  ⟨fun u hu => (h.left u hu).trans hd,fun u hu => (h.right u hu).trans hd,h.moments⟩

lemma Matched.radius (h : P.Matched Q a d n) {u : ℝ} (hu : u ∈ P.S ∪ Q.S) :
    |u-a| ≤ d := by
  exact (Finset.mem_union.mp hu).elim (h.left u) (h.right u)

/-- Signed increments are evaluated over the union of the two supports. -/
lemma variation_sum (P Q : Cloud) (f : ℝ → ℂ) :
    (∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) * f u) =
    (∑ u ∈ P.S, (P.w u : ℂ) * f u) - ∑ u ∈ Q.S, (Q.w u : ℂ) * f u := by
  simp only [Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  · exact (Finset.sum_subset Finset.subset_union_left
      (fun u _ hu => by rw [P.off u hu,Complex.ofReal_zero,zero_mul])).symm
  · exact (Finset.sum_subset Finset.subset_union_right
      (fun u _ hu => by rw [Q.off u hu,Complex.ofReal_zero,zero_mul])).symm

private lemma centered_power (h : P.Matched Q a d n) (r : ℝ) {k : ℕ} (hk : k < n) :
    ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) *
      (((r * (u-a) : ℝ) : ℂ)^k) = 0 := by
  have hm (j : ℕ) (hj : j < n) :
      ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) * (u:ℂ)^j = 0 := by
    rw [variation_sum,sub_eq_zero]
    exact_mod_cast h.moments j hj
  have hscale (u : ℝ) : ((r*(u-a) : ℝ) : ℂ) = (r:ℂ) * ((u:ℂ) + -(a:ℂ)) := by
    push_cast
    ring
  simp only [hscale,mul_pow,add_pow,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j < n := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk
  calc
    _ = ((r:ℂ)^k * (-(a:ℂ))^(k-j) * (k.choose j : ℂ)) *
        ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) * (u:ℂ)^j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    _ = 0 := by rw [hm j hj',mul_zero]

lemma Matched.cancel (h : P.Matched Q a d n) (r : ℝ) (c : ℕ → ℂ) :
    ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) *
      (∑ k ∈ Finset.range n, c k * ((r * (u-a) : ℝ) : ℂ)^k) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  calc
    _ = c k * ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) *
        ((r * (u-a) : ℝ) : ℂ)^k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by rw [centered_power h r (Finset.mem_range.mp hk),mul_zero]

end MMSE.Inverse.Cloud
