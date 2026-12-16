import ASeven

/-! # High-signal order from the unique shortest spacing -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

/-- Three ordered sites, with the left pair realizing the unique shortest spacing. -/
structure Nearest (μ : Measure ℝ) (u v z : ℝ) : Prop where
  support : ∀ x, x ∈ μ.support ↔ x = u ∨ x = v ∨ x = z
  lt : u < v
  gap : v-u < z-v

namespace Nearest

variable {μ ν : Measure ℝ} {u v z x y w δ a : ℝ}

lemma finite (h : Nearest μ u v z) : μ.support.Finite := by
  refine (show ({u,v,z} : Set ℝ).Finite by simp).subset ?_
  simpa only [subset_def,mem_insert_iff,mem_singleton_iff] using fun t => (h.support t).mp

lemma ordered (h : Nearest μ u v z)
    (hx : x ∈ μ.support) (hy : y ∈ μ.support) (he : x < y) :
    (x = u ∧ y = v) ∨ z-v ≤ y-x := by
  rcases (h.support _).mp hx with rfl|rfl|rfl <;>
    rcases (h.support _).mp hy with rfl|rfl|rfl <;>
    first | exact Or.inl ⟨rfl,rfl⟩ | right; linarith [h.lt,h.gap]

lemma spaced (h : Nearest μ u v z) : Spaced μ (v-u) := by
  intro x hx y hy he
  rcases h.ordered hx hy he with ⟨rfl,rfl⟩|hr
  · exact le_rfl
  exact h.gap.le.trans hr

lemma only_pair (h : Nearest μ u v z) (hd : 2*δ ≤ z-v) (e : Edge μ δ) :
    Edge.L e = u ∧ Edge.R e = v := by
  rcases h.ordered (Edge.left e) (Edge.right e) (Edge.ordered e) with hv|he
  · exact hv
  exact ((Edge.short e).not_ge (hd.trans he)).elim

lemma isolated (h : Nearest μ u v z) (hd : 2*δ ≤ z-v) : SingleLength μ (v-u) δ := by
  intro e
  rw [Edge.gap,(h.only_pair hd e).1,(h.only_pair hd e).2]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma moment (h : Nearest μ u v z) (hs : Spaced μ δ) (hδ : 0 < δ)
    (ha : v-u < 2*δ) (hd : 2*δ ≤ z-v) :
    (hs.mix hδ).evenMoment 0 = (v-u) * √(mass μ u * mass μ v) := by
  let e : Edge μ δ := ⟨(u,v),(h.support u).mpr (.inl rfl),
    (h.support v).mpr (.inr (.inl rfl)),h.lt,ha⟩
  rw [Mixture.evenMoment,Mixture.logMoment,tsum_eq_single e]
  · simp only [mul_zero,pow_zero,mul_one]
    rfl
  intro i hi
  exact (hi (Edge.ext (h.only_pair hd i).1 (h.only_pair hd i).2)).elim

lemma leading (h : Nearest μ u v z) (k : Nearest ν x y w)
    (hs : Spaced μ δ) (hj : Spaced ν δ) (hδ : 0 < δ)
    (ha : v-u < 2*δ) (hd : 2*δ ≤ z-v) (hm : SingleLength ν (v-u) δ)
    (hw : (hj.mix hδ).evenMoment 0 < (v-u) * √(mass μ u * mass μ v)) :
    ∀ᶠ s in atTop, mmse ν s < mmse μ s := by
  rw [← h.moment hs hδ ha hd] at hw
  have he := gap_leading (finite_second h.finite) (finite_second k.finite) hs hj hδ
    (sub_pos.mpr h.lt) ha (h.isolated hd) hm (j:=0) (by simp)
  have hp : 0 < multiplier 0 (v-u) := by simp [multiplier]; positivity
  filter_upwards [he.eventually (lt_mem_nhds (mul_pos hp (sub_pos.mpr hw))),
    eventually_gt_atTop (0:ℝ)] with s hl hs'
  exact sub_pos.mp (pos_of_mul_pos_right hl (resolutionFactor_pos _ _ hs').le)

lemma larger_gap (h : Nearest μ u v z) (k : Nearest ν x y w) (hxy : v-u < y-x) :
    ∀ᶠ s in atTop, mmse ν s < mmse μ s := by
  have hp := sub_pos.mpr h.lt
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (show v-u < 2*(v-u) by linarith)
    (lt_min h.gap hxy))
  obtain ⟨ht,hv,hy⟩ := (and_congr_right' (lt_min_iff)).mp (lt_min_iff.mp hr')
  let δ := r/2
  have hδ : 0 < δ := half_pos (hp.trans hr)
  have he (e : Edge ν δ) : False := (Edge.short e).not_ge
    (le_trans (by unfold δ; linarith only [hy]) (k.spaced _ (Edge.left e) _ (Edge.right e) (Edge.ordered e)))
  refine h.leading k (h.spaced.weaken (by unfold δ; linarith))
    (k.spaced.weaken (by unfold δ; linarith)) hδ (by unfold δ; linarith)
    (by unfold δ; linarith) (fun e => (he e).elim) ?_
  have hz (f : Edge ν δ → ℝ) : ∑' i, f i = 0 := by
    rw [show f = (fun _ => 0) from funext (fun i => (he i).elim)]
    exact tsum_zero
  rw [Mixture.evenMoment,Mixture.logMoment,hz]
  · have hu := h.spaced.positive hp ((h.support u).mpr (.inl rfl))
    have hv := h.spaced.positive hp ((h.support v).mpr (.inr (.inl rfl)))
    positivity


lemma larger_product (h : Nearest μ u v z) (k : Nearest ν x y w) (hxy : v-u = y-x)
    (hd : mass ν x * mass ν y < mass μ u * mass μ v) :
    ∀ᶠ s in atTop, mmse ν s < mmse μ s := by
  have hp := sub_pos.mpr h.lt
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (show v-u < 2*(v-u) by linarith)
    (lt_min h.gap (show v-u < w-y by rw [hxy]; exact k.gap)))
  obtain ⟨ht,hv,hy⟩ := (and_congr_right' (lt_min_iff)).mp (lt_min_iff.mp hr')
  let δ := r/2
  have hδ : 0 < δ := half_pos (hp.trans hr)
  have ha : v-u < 2*δ := by unfold δ; linarith
  have hw : 2*δ ≤ w-y := by unfold δ; linarith
  have hj := k.spaced.weaken (show δ ≤ y-x by unfold δ; linarith)
  refine h.leading k (h.spaced.weaken (by unfold δ; linarith)) hj hδ ha
    (by unfold δ; linarith) (hxy.symm ▸ k.isolated hw) ?_
  rw [k.moment hj hδ (hxy ▸ ha) hw,← hxy]
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) hd) hp

end Nearest

end Sharp

end Three

end MMSE
