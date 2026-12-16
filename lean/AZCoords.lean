import AXSites

/-! # Coordinates for ordered laws and the signed spacing constraint -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design Certificate
open scoped ContDiff

abbrev Coords := ℝ × ℝ × Nine
def reduce (z : Coords) : Params := (z.1,z.2.1,trunk z.2.2)
def origin (x : Nine) : Coords := (1,0,x)
def signedGap (z : Coords) := z.1*(z.2.2 6-z.2.2 5) - (z.2.2 8-z.2.2 7)
def roots (z : Coords) : Fin 4 → ℝ :=
  ![(first (reduce z)).cubic (z.2.2 5),(first (reduce z)).cubic (z.2.2 6),
    (Design.second (reduce z)).cubic (z.2.2 7),(Design.second (reduce z)).cubic (z.2.2 8)]

lemma reduce_smooth : ContDiff ℝ ∞ reduce := by unfold reduce trunk; fun_prop

lemma reduce_origin (x : Nine) : reduce (origin x) = base (trunk x) := rfl

lemma origin_left (x : Nine) : first (reduce (origin x)) = left9 x :=
  base_first (trunk x)

lemma origin_right (x : Nine) : Design.second (reduce (origin x)) = right9 x := rfl

lemma roots_smooth : ContDiff ℝ ∞ roots := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [roots,Triple.cubic,Triple.quad,first,Design.second,reduce,trunk] <;> fun_prop

lemma gap_smooth : ContDiff ℝ ∞ signedGap := by unfold signedGap; fun_prop

variable {x : Nine} {z₀ : Params} (A : Chart first z₀) (B : Chart Design.second z₀)

def discrepancy (z : Coords) (s : ℝ) :=
  A.response z.1 (reduce z) s - B.response 1 (reduce z) s

structure Fit (z : Coords) : Prop where
  good : reduce z ∈ domain A B
  left : Sites (first (reduce z)) (z.2.2 5) (z.2.2 6)
  right : Sites (Design.second (reduce z)) (z.2.2 7) (z.2.2 8)

lemma Certificate.Contact.spacings (h : Contact x) :
    Sites (left9 x) (x 5) (x 6) ∧ Sites (right9 x) (x 7) (x 8) := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := h.positions
  exact ⟨⟨h₁,h₃,h.solved 4,h.solved 5⟩,⟨h₂,h₄,h.solved 6,h.solved 7⟩⟩

lemma Certificate.Contact.gap_eq (h : Contact x) : x 6 - x 5 = x 8 - x 7 :=
  sub_eq_zero.mp (h.solved 8)

lemma Certificate.Contact.gap_zero (h : Contact x) : signedGap (origin x) = 0 := by
  simp [signedGap,origin,h.gap_eq]

lemma Certificate.Contact.roots_zero (h : Contact x) : roots (origin x) = 0 := by
  rw [roots,origin_left,origin_right]
  funext i
  fin_cases i
  · exact h.solved 4
  · exact h.solved 5
  · exact h.solved 6
  exact h.solved 7

section
variable (C : Chart first (base (trunk x))) (D : Chart Design.second (base (trunk x)))

lemma Certificate.Contact.fit (h : Contact x) : Fit C D (origin x) := by
  refine ⟨domain_mem C D one_pos,?_,?_⟩
  · rw [origin_left]
    exact h.spacings.1
  rw [origin_right]
  exact h.spacings.2

lemma Certificate.Contact.near (h : Contact x) :
    ∀ᶠ z in 𝓝 (origin x), roots z = 0 → Fit C D z := by
  have h₀ := h.fit C D
  have hc : ∀ᶠ z in 𝓝 (origin x), reduce z ∈ domain C D :=
    reduce_smooth.continuous.continuousAt.eventually ((domain_open C D).mem_nhds h₀.good)
  have hl : ∀ᶠ z in 𝓝 (origin x), z.2.2 5 < z.2.2 6 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h₀.left.lt
  have hr : ∀ᶠ z in 𝓝 (origin x), z.2.2 7 < z.2.2 8 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h₀.right.lt
  have hl' : ∀ᶠ z in 𝓝 (origin x), z.2.2 6-z.2.2 5 <
      other (first (reduce z)) (z.2.2 5) (z.2.2 6)-z.2.2 6 := by
    refine (isOpen_lt ?_ ?_).mem_nhds h₀.left.gap <;>
      (try simp only [other,first,reduce,trunk]) <;> fun_prop
  have hr' : ∀ᶠ z in 𝓝 (origin x), z.2.2 8-z.2.2 7 <
      other (Design.second (reduce z)) (z.2.2 7) (z.2.2 8)-z.2.2 8 := by
    refine (isOpen_lt ?_ ?_).mem_nhds h₀.right.gap <;>
      (try simp only [other,Design.second,reduce,trunk]) <;> fun_prop
  filter_upwards [hc,hl,hr,hl',hr'] with z h₁ h₂ h₃ h₄ h₅ hz
  exact ⟨h₁,⟨h₂,h₄,congrFun hz 0,congrFun hz 1⟩,⟨h₃,h₅,congrFun hz 2,congrFun hz 3⟩⟩

end


end Sharp

end Three

end MMSE
