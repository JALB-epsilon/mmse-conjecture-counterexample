import HBAffine
import HBPartition

/-! # Expansion of oriented half-gaps and extreme half-lines -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Horizon

namespace GapReduction

variable {S : Finset ℝ} {w : ℝ → ℝ} {p q c ε x z t l r L s : ℝ}

private lemma half_sum (hw : 0 < w p) (hp : p ∈ S) (hq : q ∈ S) (hne : q ≠ p)
    (hε : ε^2 = 1) (ha : p = c + ε*L) (hb : q = c - ε*L) (s y : ℝ) :
    (∑ i ∈ S, ratio w c ε p s y i) =
      1 + rel w p q * Real.exp (-s * (2*L) * y) +
        ∑ i ∈ (S.erase p).erase q, rel w p i *
          Real.exp (-s * (offset c p i + rise ε p i * y)) := by
  have hr : ratio w c ε p s y q =
      rel w p q * Real.exp (-s * (2*L) * y) := by
    rw [ratio,half_offset ha hb,half_rise hε ha hb,sub_self,mul_zero,zero_div,zero_add,
      ← mul_assoc (-s)]
  rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne,hq⟩),
    ratio_self hw,hr,← add_assoc]
  rfl

lemma half_expand (halves : HalfExpansion) (hw : ∀ i ∈ S, 0 < w i)
    (hx : x ∈ S) (z : ℝ) (hp : p ∈ S) (hq : q ∈ S) (hne : q ≠ p)
    (hε : ε^2 = 1) (hL : 0 < L) (ha : p = c + ε*L) (hb : q = c - ε*L)
    (haway : ∀ i ∈ S, i ≠ p → i ≠ q → 0 < (i-p)*(i-q)) :
    Expand (fun s => √s * ∫ y in Ioc (0:ℝ) L, flux S w x z s (c+ε*y)) := by
  obtain ⟨δ,hδ,hl⟩ := half_lower ha hb haway
  have hr (i : ℝ) (hi : i ∈ S) : 0 ≤ rel w p i := (div_pos (hw _ hi) (hw _ hp)).le
  have h := halves ((S.erase p).erase q) (rel w p) (rise ε p) (offset c p)
    (2*L) (rel w p q) (level c p x z) (drift c ε p x z) L δ (by positivity)
    (hr q hq) hL hδ (fun i hi => hr i (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hi))) hl (half_phase hε ha hb haway hx z)
  refine (h.scale (w p)⁻¹).congr fun s _ => ?_
  simp only [flux_factored (hw _ hp) hε, half_sum (hw _ hp) hp hq hne hε ha hb,
    integral_const_mul]
  rw [mul_left_comm]

private lemma tail_sum (hw : 0 < w p) (hp : p ∈ S) (ε s y : ℝ) :
    (∑ i ∈ S, ratio w p ε p s y i) =
      1 + ∑ i ∈ S.erase p, rel w p i * Real.exp (-s * (offset p p i + rise ε p i * y)) := by
  rw [← Finset.add_sum_erase _ _ hp, ratio_self hw]
  rfl

lemma tail_expand (tails : TailExpansion) (hw : ∀ i ∈ S, 0 < w i)
    (hx : x ∈ S) (hz : z ∈ S) (hp : p ∈ S) (hε : ε^2 = 1)
    (hout : ∀ i ∈ S, 0 ≤ ε*(p-i)) :
    Expand (fun s => √s * ∫ y in Ioi (0:ℝ), flux S w x z s (p+ε*y)) := by
  have hself : phi p p = 0 := by simp [phi]
  have hl : 0 ≤ level p p x z := by
    rw [level,hself,sub_zero]
    exact add_nonneg (phi_nonneg _ _) (phi_nonneg _ _)
  have hd : 0 ≤ drift p ε p x z := by
    rw [drift,show p+p-x-z = (p-x)+(p-z) by ring,mul_add]
    exact add_nonneg (hout x hx) (hout z hz)
  have hoff (i : ℝ) (hi : i ∈ S.erase p) : 0 < offset p p i := by
    rw [offset,hself,sub_zero]
    exact phi_pos (Finset.mem_erase.mp hi).1
  obtain ⟨δ,hδ,hmin⟩ := common_lower _ _ hoff
  have h := tails (S.erase p) (rel w p) (rise ε p) (offset p p)
    (level p p x z) (drift p ε p x z) δ hl hd hδ
    (fun i hi => (div_pos (hw i (Finset.mem_of_mem_erase hi)) (hw p hp)).le)
    (fun i hi => hout i (Finset.mem_of_mem_erase hi)) hmin
  refine (h.scale (w p)⁻¹).congr fun s _ => ?_
  simp only [flux_factored (hw _ hp) hε, tail_sum (hw _ hp) hp, integral_const_mul]
  rw [mul_left_comm]

lemma gap_expand (halves : HalfExpansion) (hw : ∀ i ∈ S, 0 < w i) (hx : x ∈ S)
    (z : ℝ) (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (hadj : ∀ i ∈ S, i ≤ l ∨ r ≤ i) :
    Expand (fun s => √s * ∫ t in Ioc l r, flux S w x z s t) := by
  let c := (l+r)/2
  let L := (r-l)/2
  have hL : 0 < L := half_pos (sub_pos.mpr hlr)
  have h₁ : c-L = l := by dsimp [c,L]; ring
  have h₂ : c+L = r := by dsimp [c,L]; ring
  have ha (i : ℝ) (hi : i ∈ S) (hil : i ≠ l) (hir : i ≠ r) : 0 < (i-l)*(i-r) := by
    rcases hadj i hi with h|h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne h hil))
        (sub_neg.mpr (h.trans_lt hlr))
    exact mul_pos (sub_pos.mpr (hlr.trans_le h)) (sub_pos.mpr (lt_of_le_of_ne h hir.symm))
  have hb (i : ℝ) (hi : i ∈ S) (hir : i ≠ r) (hil : i ≠ l) : 0 < (i-r)*(i-l) := by
    rw [mul_comm]
    exact ha i hi hil hir
  have left := half_expand (c:=c) halves hw hx z hl hr hlr.ne'
    (by norm_num : (-1:ℝ)^2 = 1) hL (by linarith only [h₁]) (by linarith only [h₂]) ha
  have right := half_expand (c:=c) halves hw hx z hr hl hlr.ne
    (by norm_num : (1:ℝ)^2 = 1) hL (by linarith only [h₂]) (by linarith only [h₁]) hb
  refine join_at (F := flux S w x z)
    (fun _ hs => flux_int hw hx z (zero_lt_one.trans_le hs))
    (show l ≤ c by linarith only [h₁,hL]) (show c ≤ r by linarith only [h₂,hL])
    (left.congr ?_) (right.congr ?_)
  · intro s _
    simp only [neg_one_mul,← sub_eq_add_neg,reflect_half _ c hL.le,h₁]
  intro s _
  simp only [one_mul,move_half _ c hL.le,h₂]

lemma flux_expand (halves : HalfExpansion) (tails : TailExpansion)
    (hw : ∀ i ∈ S, 0 < w i) (hx : x ∈ S) (hz : z ∈ S) :
    Expand (fun s => √s * ∫ t, flux S w x z s t) := by
  have hn : S.Nonempty := ⟨x,hx⟩
  have hi (s : ℝ) (hs : 1 ≤ s) := flux_int hw hx z (zero_lt_one.trans_le hs)
  have left := tail_expand tails hw hx hz (S.min'_mem hn) (by norm_num : (-1:ℝ)^2 = 1)
    (fun i hi => by linarith only [S.min'_le i hi])
  have right := tail_expand tails hw hx hz (S.max'_mem hn) (by norm_num : (1:ℝ)^2 = 1)
    (fun i hi => by linarith only [S.le_max' i hi])
  have inner := join_gaps hi hn (fun _ hl _ hr => gap_expand halves hw hx z hl hr)
  refine join_all hi (S.min'_le_max' hn) (left.congr ?_) inner (right.congr ?_)
  · intro s _
    simp only [neg_one_mul,← sub_eq_add_neg,reflect_tail]
  intro s _
  simp only [one_mul,move_tail]

end GapReduction

end Horizon

end MMSE
