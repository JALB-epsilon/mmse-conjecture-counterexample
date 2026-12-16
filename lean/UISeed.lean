import UVAdjust
import UGStep

/-! # A pair with common sites and a distinguished atom -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace LatticeCloud

variable {P Q : Cloud} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}


def baseline (m : ℕ) : ℝ := 1/(2*((m:ℝ)+1))
lemma baseline_pos (m : ℕ) : 0 < baseline m := by unfold baseline; positivity

def source (m : ℕ) : Cloud where
  S := nodes m
  w := fun x => if x ∈ nodes m then baseline m + if x = node m then 1/2 else 0 else 0
  nonempty := ⟨_,nodes_neg m⟩
  pos := by
    intro x hx
    rw [if_pos hx]
    exact add_pos_of_pos_of_nonneg (baseline_pos m) (by split <;> norm_num)
  off := fun _ h => if_neg h

lemma source_weight (hx : x ∈ nodes m) :
    (source m).w x = baseline m + if x = node m then 1/2 else 0 := if_pos hx

lemma source_floor (x : ℝ) (hx : x ∈ (source m).S) : baseline m ≤ (source m).w x := by
  rw [source_weight hx]
  exact le_add_of_nonneg_right (by split <;> norm_num)

lemma source_upper (m : ℕ) (x : ℝ) : (source m).w x ≤ baseline m + 1/2 := by
  by_cases h : x ∈ (source m).S
  · rw [source_weight h]
    split <;> linarith
  rw [(source m).off x h]
  linarith [baseline_pos m]

lemma source_total (m : ℕ) : (source m).total = 1 := by
  have h : (source m).total =
      ∑ x ∈ nodes m, (baseline m + if x = node m then 1/2 else 0) :=
    Finset.sum_congr rfl (fun _ hx => source_weight hx)
  rw [h,Finset.sum_add_distrib,Finset.sum_const,nodes_card,nsmul_eq_mul,
    Finset.sum_ite_eq',if_pos (nodes_mem (le_refl m)),baseline]
  push_cast
  have hp : 0 < (m:ℝ)+1 := by positivity
  field_simp
  ring

lemma source_space (m : ℕ) : (source m).Spaced 1 :=
  fun _ hx _ hy hn => nodes_gap hx hy hn

lemma delta_located (m : ℕ) : Located (source m) (delta m) := by
  intro x hx
  exact if_neg hx



lemma perturbed (hm : 1 ≤ m) (ha : Real.exp (-a) ≤ baseline m / 2)
    (hb : 0 < b) :
    ∃ (ε : ℝ) (P : Cloud), 0 < ε ∧ ε ≤ 1/8 ∧ P.S = (source m).S ∧
      P.total = 1 ∧ P.Controlled a ∧ P.Spaced 1 ∧
      P.Matched (source m) 0 (m+1) m ∧ P.variation (source m) ≤ b ∧
      1/4 ≤ P.w (node m) ∧ ∀ y, (source m).w y + ε ≤ P.w (node m) := by
  obtain ⟨τ,ht,he,hl,hu⟩ := small_exists (source m) (delta m) (half_pos (baseline_pos m)) hb
  let P := adjust (source m) (delta m) τ
  have hs : P.S = (source m).S := adjust_sites _ _ _
  have h := adjusts (delta_located m) (baseline_pos m) source_floor ht hl
  have hj : P.Matched (source m) 0 (m+1) m := by
    refine delta_matched (τ:=τ) hs.subset (Finset.Subset.refl _) fun x => ?_
    rw [show P.w x = _ from h.weight x,add_sub_cancel_left]
  have hw : P.w (node m) = baseline m + 1/2 + τ := by
    rw [show P.w (node m) = _ from h.weight _,source_weight (nodes_mem (le_refl m)),
      if_pos rfl,delta_last,mul_one]
  have ht1 := (total_matched hm hj).trans (source_total m)
  refine ⟨τ,P,ht,he,hs,ht1,⟨by linarith only [ht1],?_⟩,?_,hj,h.variation.trans hu,?_,?_⟩
  · intro x hx
    exact ha.trans (h.floor x (hs ▸ hx))
  · rw [Cloud.Spaced,hs]
    exact source_space m
  · linarith only [hw,baseline_pos m,ht]
  intro y
  linarith only [hw,source_upper m y]


end LatticeCloud

namespace Placement

variable {m : ℕ}


def SeedEstimate (m : ℕ) : Prop :=
  ∀ᶠ a : ℝ in atTop, ∀ d : ℝ, 1 ≤ d → ∀ b : ℝ, 0 < b →
    ∃ η > 0, ∀ P Q : Cloud, P.S = Q.S → P.Controlled a → Q.Controlled a →
      P.Spaced 1 → Q.Spaced 1 → P.Matched Q 0 d m → P.variation Q ≤ η →
      Small (P.profile - Q.profile) b

open LatticeCloud

lemma seed_initial (hm : 1 ≤ m) (est : SeedEstimate m) : Initial m := by
  obtain ⟨a,ha,hτ⟩ := (est.and (eventually_ge_atTop (-Real.log (baseline m/2)))).exists
  have hf : Real.exp (-a) ≤ baseline m/2 := by
    rw [← Real.exp_log (half_pos (baseline_pos m))]
    exact Real.exp_le_exp.mpr (by linarith only [hτ])
  have hq : (source m).Controlled a := by
    refine ⟨by rw [source_total]; norm_num,fun x hx => hf.trans ?_⟩
    linarith only [baseline_pos m,source_floor x hx]
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (3000*(m:ℝ))] with L hL hM
  have hl : 0 ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hc (P : Cloud) (hp : P.Controlled a) : P.Controlled (5*L) :=
    ⟨hp.total_le,fun x hx => (Real.exp_le_exp.mpr (by linarith only [hL,hl])).trans
      (hp.floor x hx)⟩
  have hs (P : Cloud) (hp : P.Spaced 1) : P.Spaced (Real.exp (-L/3000)) :=
    fun x hx y hy hxy => le_trans (Real.exp_le_one_iff.mpr (by linarith)) (hp x hx y hy hxy)
  obtain ⟨η,hη,hh⟩ := ha (m+1) (by simp) _ (Real.exp_pos (-L))
  obtain ⟨ε,P,he,he',hsame,ht,hp,hps,hj,hv,hb,hg⟩ := perturbed hm hf hη
  have hr : reserve L ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨max (P.moment 2) ((source m).moment 2) + reserve L,LatticeCloud.node m,ε,P,source m,he,he',
    ⟨ht.trans (source_total m).symm,ht.ge,hc _ hp,hc _ hq,hs _ hps,hs _ (source_space m),
      hj.mono ?_⟩,
    ⟨by linarith only [ht,hr],add_le_add_left (le_max_left _ _) _,
      add_le_add_left (le_max_right _ _) _,hb,hg⟩,hh P _ hsame hp hq hps (source_space m) hj hv⟩
  linarith only [hM,Real.add_one_le_exp (L/3000)]


end Placement

end Inverse

end MMSE
