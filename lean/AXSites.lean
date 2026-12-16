import AXGap
import AYProduct

/-! # Recovering the ordered support and its shortest pair -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

structure Sites (p : Triple ℝ) (u v : ℝ) : Prop where
  lt : u < v
  gap : v-u < other p u v-v
  first : p.cubic u = 0
  second : p.cubic v = 0

namespace Sites

variable {p : Triple ℝ} {u v t : ℝ}

lemma root (h : Sites p u v) (ht : p.cubic t = 0) :
    t = u ∨ t = v ∨ t = other p u v := by
  have he : (v-u)*((t-u)*(t-v)*(t-other p u v)) = 0 := by
    have h₁ := h.first
    have h₂ := h.second
    unfold Triple.cubic Triple.quad at h₁ h₂ ht
    unfold other
    linear_combination (v-u)*ht + (t-v)*h₁ - (t-u)*h₂
  have hz := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h.lt.ne')
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using hz

lemma support (h : Sites p u v) (X : Spectrum p) :
    ∀ t, t ∈ X.S ↔ t = u ∨ t = v ∨ t = other p u v := by
  have hz : X.S = {u,v,other p u v} := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using h.root (X.eq_zero ht)
    have hw : v < other p u v := by linarith only [h.lt,h.gap]
    rw [X.card,Finset.card_insert_of_notMem (by simp [h.lt.ne,(h.lt.trans hw).ne]),
      Finset.card_pair hw.ne]
  simp only [hz,Finset.mem_insert,Finset.mem_singleton,implies_true]

lemma actual (h : Sites p u v) (X : Spectrum p) :
    Nearest X.law u v (other p u v) ∧
    mass X.law u = p.w u ∧ mass X.law v = p.w v := by
  refine ⟨⟨?_,h.lt,h.gap⟩,?_,?_⟩
  · rw [X.support]
    exact h.support X
  · exact atomic_mass ((h.support X u).mpr (.inl rfl)) (X.positive_weight u)
  exact atomic_mass ((h.support X v).mpr (.inr (.inl rfl))) (X.positive_weight v)

open Design Sampling

lemma scaled {q : Params → Triple ℝ} {z₀ z : Params} (A : Chart q z₀)
    (hz : z ∈ A.U) {r : ℝ} (hr : 0 < r) (h : Sites (q z) u v) :
    Nearest (A.priorAt r z) (r*u) (r*v) (r*other (q z) u v) := by
  obtain ⟨X,hX⟩ := A.model _ hz
  let f (i : Fin 3) := r*X.site i
  let T := Finset.univ.image f
  let w (x : ℝ) := (q z).w (x/r)
  have hi : Function.Injective f := fun i j he => X.distinct (mul_left_cancel₀ hr.ne' he)
  have he : A.priorAt r z = atomic T w := by
    rw [Chart.priorAt,prior,atomic,Finset.sum_image hi.injOn]
    simp only [f,w,Chart.massAt,mul_div_cancel_left₀ _ hr.ne',hX]
  refine ⟨?_,mul_lt_mul_of_pos_left h.lt hr,?_⟩
  · rw [he,atomic_support (fun _ _ => X.positive_weight _)]
    have hs (x : ℝ) : x ∈ T ↔ ∃ t ∈ X.S, r*t = x := by
      constructor
      · intro hx
        obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp hx
        exact ⟨X.site i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hi'⟩
      rintro ⟨t,ht,rfl⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    intro x
    rw [Finset.mem_coe,hs]
    simp only [h.support X]
    constructor
    · rintro ⟨t,ht,rfl⟩
      rcases ht with rfl|rfl|rfl <;> simp
    rintro (rfl|rfl|rfl)
    · exact ⟨u,.inl rfl,rfl⟩
    · exact ⟨v,.inr (.inl rfl),rfl⟩
    exact ⟨_,.inr (.inr rfl),rfl⟩
  rw [← mul_sub,← mul_sub]
  exact mul_lt_mul_of_pos_left h.gap hr

end Sites

end Sharp

end Three

end MMSE
