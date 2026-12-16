import UGStep
import ULSequence

/-! # Iteration with bounded mass and moments -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}


variable {M T ε : ℝ}

structure Stage (m : ℕ) (M x ε T : ℝ) where
  level : ℝ
  P : Cloud
  Q : Cloud
  large : T ≤ level
  valid : State m M x ε level P Q

lemma iterate (first : Initial m) (next : Step m) :
    ∃ (M x ε : ℝ) (L : ℕ → ℝ) (P Q : ℕ → Cloud),
      0 < ε ∧ Tendsto L atTop atTop ∧
      (∀ n, (P n).Extends (P (n+1))) ∧ (∀ n, (Q n).Extends (Q (n+1))) ∧
      ∀ n, State m M x ε (L n) (P n) (Q n) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (next.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨L,⟨M,x,ε,P,Q,he,hε,h⟩,hL⟩ := (first.and (eventually_ge_atTop T)).exists
  let X := Stage m M x ε T
  let start : X := ⟨L,P,Q,hL,h⟩
  have hs (s : X) : ∃ r : X, s.level + 1 ≤ r.level ∧
      s.P.Extends r.P ∧ s.Q.Extends r.Q := by
    obtain ⟨nx,sl⟩ := hT _ s.large
    obtain ⟨P',Q',hp,hq,h'⟩ := nx M x ε s.P s.Q hε s.valid
    have h1 : s.level + 1 ≤ 1000*s.level := by linarith only [sl]
    exact ⟨⟨_,P',Q',s.large.trans (by linarith only [h1]),h'⟩,h1,hp,hq⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hs
  let g : ℕ → X := fun n => f^[n] start
  have hg (n : ℕ) : (g n).level + 1 ≤ (g (n+1)).level ∧
      (g n).P.Extends (g (n+1)).P ∧ (g n).Q.Extends (g (n+1)).Q := by
    rw [show g (n+1) = f (g n) from Function.iterate_succ_apply' f n start]
    exact hf _
  refine ⟨M,x,ε,fun n => (g n).level,fun n => (g n).P,fun n => (g n).Q,he,?_,
    fun n => (hg n).2.1,fun n => (hg n).2.2,fun n => (g n).valid⟩
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro n
  change (n:ℝ) ≤ (g n).level
  induction n with
  | zero => exact (by norm_num : ((0:ℕ):ℝ) ≤ 1).trans (hT _ (g 0).large).2
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (add_le_add_left ih 1).trans (hg n).1

lemma countable_of_iteration (first : Initial m) (next : Step m) (inv : Inversion Small) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ congruent μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨M,x,ε,L,P,Q,he,ht,hP,hQ,h⟩ := iterate first next
  refine countable_counterexample_of_sequence (C:=max M 2) (x:=x) he hP hQ
    (fun n => (h n).ready.equal) (fun n => (h n).ready.left.total_le.trans (le_max_right _ _))
    ?_ (fun n => (h n).safe.gap) ?_
  · intro n
    have hr : 0 < reserve (L n) := Real.exp_pos _
    constructor
    · apply le_trans _ (le_max_left M 2)
      linarith only [hr,(h n).safe.secondP]
    apply le_trans _ (le_max_left M 2)
    linarith only [hr,(h n).safe.secondQ]
  obtain ⟨K,_,hk⟩ := inv
  intro t
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero (fun _ => abs_nonneg _) (fun n => hk _ _ _ (h n).small t)
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ht)).const_mul K


end Placement

end Inverse

end MMSE
