import AXGrid

/-! # Planar intermediate values on a rectangle -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

namespace Grid

def bit (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma same_bit {x y ε : ℝ} (hx : ε ≤ |x|) (hy : dist x y < ε) : bit y = bit x := by
  rw [Real.dist_eq,abs_lt] at hy
  by_cases h : 0 < x
  · rw [abs_of_pos h] at hx
    rw [bit,bit,if_pos h,if_pos (by linarith only [hy.2,hx])]
  rw [abs_of_nonpos (le_of_not_gt h)] at hx
  rw [bit,bit,if_neg h,if_neg (by linarith only [hy.1,hx])]

def Steady {X : Type} [MetricSpace X] (f : X → ℝ) (S : Set X) (δ : ℝ) (x : X) :=
  ∀ y ∈ S, dist x y < δ → bit (f y) = bit (f x)

lemma stable {X : Type} [MetricSpace X] {S : Set X} (hc : IsCompact S) (hn : S.Nonempty)
    {f g : X → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ x ∈ S, f x = 0 → g x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, Steady f S δ x ∨ Steady g S δ x := by
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hn (hf.abs.add hg.abs)
  let ε := (|f z| + |g z|)/2
  have he : 0 < ε := by
    by_cases hd : f z = 0
    · have := abs_pos.mpr (h z hz hd)
      unfold ε
      positivity
    have := abs_pos.mpr hd
    unfold ε
    positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf) ε he
  obtain ⟨r,hr,hv⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hg) ε he
  refine ⟨min δ r,lt_min hδ hr,fun x hx => ?_⟩
  have hl : 2*ε ≤ |f x|+|g x| := by
    unfold ε
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hmin hx
  rcases le_total ε |f x| with h₁|h₁
  · exact Or.inl fun y hy hd => same_bit h₁ (hu x hx y hy (lt_min_iff.mp hd).1)
  exact Or.inr fun y hy hd =>
    same_bit (show ε ≤ |g x| by linarith only [hl,h₁]) (hv x hx y hy (lt_min_iff.mp hd).2)

end Grid

open Grid

/-- Simultaneous intermediate values of two continuous functions on a rectangle. -/
theorem rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hl : ∀ y ∈ Icc c d, f (a,y) < 0) (hr : ∀ y ∈ Icc c d, 0 < f (b,y))
    (hb : ∀ x ∈ Icc a b, g (x,c) < 0) (ht : ∀ x ∈ Icc a b, 0 < g (x,d)) :
    ∃ z ∈ Icc a b ×ˢ Icc c d, f z = 0 ∧ g z = 0 := by
  by_contra! h
  obtain ⟨δ,hδ,hst⟩ := stable (isCompact_Icc.prod isCompact_Icc)
    ((nonempty_Icc.mpr hab).prod (nonempty_Icc.mpr hcd)) hf hg h
  obtain ⟨N,hn⟩ := exists_nat_gt (max ((b-a)/δ) ((d-c)/δ))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have hp := (div_nonneg (sub_nonneg.mpr hab) hδ.le).trans_lt hn₁
  let X := atNode a b N
  let Y := atNode c d N
  have hx (i : ℕ) (hi : i ≤ N) : X i ∈ Icc a b := within hab hp hi
  have hy (i : ℕ) (hi : i ≤ N) : Y i ∈ Icc c d := within hcd hp hi
  let F (i j : ℕ) := bit (f (X i,Y j))
  let G (i j : ℕ) := bit (g (X i,Y j))
  refine obstruction (N:=N) F G ?_ ?_ ?_ ?_ ?_
  · intro i hi
    dsimp only [F]
    rw [show X 0 = a from start _ _ _,bit,if_neg (hl _ (hy i hi)).not_gt]
  · intro i hi
    dsimp only [F]
    rw [show X N = b from finish _ _ hp,bit,if_pos (hr _ (hy i hi))]
  · intro i hi
    dsimp only [G]
    rw [show Y 0 = c from start _ _ _,bit,if_neg (hb _ (hx i hi)).not_gt]
  · intro i hi
    dsimp only [G]
    rw [show Y N = d from finish _ _ hp,bit,if_pos (ht _ (hx i hi))]
  intro i hi j hj
  have dx : dist (X i) (X (i+1)) < δ := step hab hp hδ hn₁ _
  have dy : dist (Y j) (Y (j+1)) < δ := step hcd hp hδ hn₂ _
  have he (k : ℝ × ℝ → ℝ) (hk : Steady k (Icc a b ×ˢ Icc c d) δ (X i,Y j)) :
      ConstantCell (fun u v => bit (k (X u,Y v))) i j := by
    refine ⟨hk (X (i+1),Y j) ⟨hx _ hi,hy _ hj.le⟩ ?_,
      hk (X i,Y (j+1)) ⟨hx _ hi.le,hy _ hj⟩ ?_,
      hk (X (i+1),Y (j+1)) ⟨hx _ hi,hy _ hj⟩ ?_⟩
    · exact Prod.dist_eq.trans_lt (max_lt dx (by simpa using hδ))
    · exact Prod.dist_eq.trans_lt (max_lt (by simpa using hδ) dy)
    exact Prod.dist_eq.trans_lt (max_lt dx dy)
  exact (hst (X i,Y j) ⟨hx _ hi.le,hy _ hj.le⟩).imp (he f) (he g)

end Sharp

end Three

end MMSE
