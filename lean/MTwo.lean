import MTransport

/-! # Two atoms and the exact short-pair contribution -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

open Edge

omit [IsProbabilityMeasure μ] in
lemma two_gap (hx : x < z) (hμ : μ.support = {x,z}) : Spaced μ (z-x) := by
  intro a ha b hb h
  rw [hμ] at ha hb
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> linarith

def two_edge (hx : x < z) (hμ : μ.support = {x,z}) : Edge μ (z-x) :=
  ⟨(x,z),by rw [hμ];simp,by rw [hμ];simp,hx,by dsimp;linarith⟩

omit [IsProbabilityMeasure μ] in
lemma only_edge (e : Edge μ d) (he : μ.support = {L e,R e}) (f : Edge μ d) : f = e := by
  have hl := left f
  have hr := right f
  rw [he] at hl hr
  simp only [mem_insert_iff,mem_singleton_iff] at hl hr
  have h1 := ordered e
  have h2 := ordered f
  apply Edge.ext <;> rcases hl with h|h <;> rcases hr with h'|h' <;> linarith

omit [IsProbabilityMeasure μ] in
lemma two_weight (e : Edge μ d) (he : μ.support = {L e,R e}) : weight μ d = w e :=
  tsum_eq_single e (fun f h => False.elim (h (only_edge e he f)))

omit [IsProbabilityMeasure μ] in
lemma two_common (e : Edge μ d) (he : μ.support = {L e,R e}) (hg : gap e = d) :
    common μ d (ratio e) := by
  constructor <;> intro f <;> rw [only_edge e he f]
  exact hg

lemma two_exact (hd : 0 < d) (H : Spaced μ d) (hi : Integrable (fun x : ℝ => x^2) μ)
    (e : Edge μ d) (he : μ.support = {L e,R e}) (s : ℝ) :
    mmse μ s = shortMM μ d s := by
  refine le_antisymm (integral_mono (risk_int hi _) (H.short_int hd hi _) ?_)
    (H.residual_nonneg hd hi _)
  intro y
  let v := bary (L e) (R e) (W μ s y (L e)) (W μ s y (R e))
  refine (minimum hi s y v).trans (le_trans ?_ (H.singleton_cost hd hi e s y))
  have hh : cost μ s y v = ∑ x ∈ ({L e,R e} : Finset ℝ), W μ s y x*(x-v)^2 := by
    apply (H.costs hd hi s y v).unique
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    have hm : x ∉ μ.support := by simpa [he] using hx
    simp [W,mass_off hm]
  rw [hh,Finset.sum_pair (ordered e).ne]
  exact (pair_tight (H.W_pos hd (left e) s y) (H.W_pos hd (right e) s y) _ _).le

omit [IsProbabilityMeasure μ] in
lemma edge_nonempty (hp : 0 < weight μ d) : Nonempty (Edge μ d) := by
  by_contra h
  haveI := not_nonempty_iff.mp h
  simp [weight] at hp

lemma edge_masses (hd : 0 < d) (H : Spaced μ d) (e : Edge μ d) :
    p e = w e*Real.exp (ratio e/2) ∧ q e = w e*Real.exp (-(ratio e/2)) :=
  recover_mass (p_pos e H hd) (q_pos e H hd)

lemma two_match (hd : 0 < d) (H : Spaced μ d) (J : Spaced ν d)
    (e : Edge μ d) (f : Edge ν d) (he : μ.support = {L e,R e})
    (hg : gap f = gap e) (hw : w f = w e) (hr : |ratio f| = |ratio e|) :
    congruent μ ν := by
  obtain ⟨hl,hR⟩ := edge_masses hd H e
  obtain ⟨hl',hR'⟩ := edge_masses hd J f
  unfold p q at *
  unfold gap at hg
  rcases abs_eq_abs.mp hr with h|h
  · rw [hw,h] at hl' hR'
    apply translate hd H J (L f-L e)
    rw [he]
    intro x hx
    rcases hx with rfl|hx
    · rw [sub_add_cancel]
      exact hl.trans hl'.symm
    rw [mem_singleton_iff] at hx
    rw [show L f-L e+x = R f by linarith,hx]
    exact hR.trans hR'.symm
  rw [hw,h,neg_div] at hl' hR'
  rw [neg_neg] at hR'
  apply reflect hd H J (L f+R e)
  rw [he]
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with hx|hx
  · rw [show L f+R e-x = R f by linarith,hx]
    exact hl.trans hR'.symm
  rw [hx,add_sub_cancel_right]
  exact hR.trans hl'.symm


end MMSE
