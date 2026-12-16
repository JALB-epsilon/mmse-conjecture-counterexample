import MBinary

/-! # A lower bound by short edges with equality conditions -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

open Edge
namespace Spaced
variable (H : Spaced μ d) (hd : 0 < d) (hi : Integrable (fun x : ℝ => x^2) μ)
include H hd hi

lemma allocation (s y v : ℝ) :
    Summable (pair (μ:=μ) (d:=d) s y) ∧ shortRisk μ d s y ≤ cost μ s y v ∧
    (cost μ s y v ≤ shortRisk μ d s y → ∀ e : Edge μ d, L e < v ∧ v < R e) := by
  let F := fun x => W μ s y x*out v x
  let G := fun x => W μ s y x*into v x
  have hf (x) : 0 ≤ F x := mul_nonneg (W_nonneg _ _ _ _) (sq_nonneg _)
  have hg (x) : 0 ≤ G x := mul_nonneg (W_nonneg _ _ _ _) (sq_nonneg _)
  have ha : HasSum (fun x => F x+G x) (cost μ s y v) := by
    simpa only [F,G,←mul_add,split] using
      (show HasSum (fun x => W μ s y x*(x-v)^2) (cost μ s y v) from H.costs hd hi s y v)
  have hF := ha.summable.of_nonneg_of_le hf (fun x => le_add_of_nonneg_right (hg x))
  have hG := ha.summable.of_nonneg_of_le hg (fun x => le_add_of_nonneg_left (hf x))
  have hL : Summable (fun e : Edge μ d => F (L e)) := hF.comp_injective H.L_inj
  have hR : Summable (fun e : Edge μ d => G (R e)) := hG.comp_injective H.R_inj
  have hc (e : Edge μ d) : pair s y e ≤ F (L e)+G (R e) ∧
      (F (L e)+G (R e) ≤ pair s y e → L e < v ∧ v < R e) :=
    directed (H.W_pos hd (left e) s y) (H.W_pos hd (right e) s y) (ordered e) v
  have hu : (∑' e : Edge μ d, (F (L e)+G (R e))) ≤ cost μ s y v := by
    rw [← ha.tsum_eq,hF.tsum_add hG,hL.tsum_add hR]
    exact add_le_add
      (hL.tsum_le_tsum_of_inj L H.L_inj (fun x _ => hf x) (fun _ => le_rfl) hF)
      (hR.tsum_le_tsum_of_inj R H.R_inj (fun x _ => hg x) (fun _ => le_rfl) hG)
  have hb : Summable (pair (μ:=μ) (d:=d) s y) :=
    (hL.add hR).of_nonneg_of_le (fun _ => loss_nonneg _ _ _ _ _) (fun e => (hc e).1)
  refine ⟨hb,(hb.tsum_le_tsum (fun e => (hc e).1) (hL.add hR)).trans hu,fun hv e => ?_⟩
  apply (hc e).2
  by_contra! h
  exact (hb.tsum_lt_tsum (fun i => (hc i).1) h (hL.add hR)).not_ge (hu.trans hv)

lemma pair_sum (s y : ℝ) : Summable (pair (μ:=μ) (d:=d) s y) :=
  (H.allocation hd hi s y 0).1

lemma lower (s y : ℝ) : shortRisk μ d s y ≤ risk μ s y :=
  (H.allocation hd hi s y (average μ s y)).2.1

lemma singleton_cost (e : Edge μ d) (s y : ℝ) : pair s y e ≤ shortRisk μ d s y :=
  (H.pair_sum hd hi s y).le_tsum e (fun _ _ => loss_nonneg _ _ _ _ _)

lemma saturation (e : Edge μ d) (he : risk μ s y ≤ shortRisk μ d s y) :
    μ.support = {L e,R e} := by
  let m := average μ s y
  have hl := (H.allocation hd hi s y m).2.2 he
  have ht : shortRisk μ d s y = pair s y e :=
    tsum_eq_single e (fun f h => False.elim (h (H.unique_cross (hl f) (hl e))))
  apply Subset.antisymm _ (by simp [insert_subset_iff,left,right])
  intro x hx
  by_contra h
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
  have hn : x ≠ m := by
    intro hx'
    have h1 := short e
    unfold gap at h1
    have hv := hl e
    rw [← hx'] at hv
    linarith [H _ (left e) _ hx hv.1,H _ hx _ (right e) hv.2]
  have hp := mul_pos (H.W_pos hd hx s y) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  have hu := (H.costs hd hi s y m).summable.sum_le_tsum ({x,L e,R e} : Finset ℝ)
    (fun i _ => mul_nonneg (W_nonneg _ _ _ _) (sq_nonneg _))
  rw [Finset.sum_insert (by simp [h.1,h.2]),Finset.sum_pair (ordered e).ne,
    (H.costs hd hi s y m).tsum_eq] at hu
  rw [ht] at he
  have hb : pair s y e ≤ W μ s y (L e)*(L e-m)^2+W μ s y (R e)*(R e-m)^2 :=
    pair_min (H.W_pos hd (left e) s y) (H.W_pos hd (right e) s y) _ _ m
  exact (lt_add_of_pos_left _ hp).not_ge (hu.trans (he.trans hb))
end Spaced


end MMSE
