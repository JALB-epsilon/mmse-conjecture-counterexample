import AXRectangle

/-! # Persistence of the strict boundary signs under perturbation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma tube {K : Set Y} {x : X} {p : X × Y → Prop} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ v in 𝓝 (x,y), p v) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ K, p (u,y) := by
  have hs : {v | p v} ∈ 𝓝 x ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall (fun y hy => by
    rw [← nhds_prod_eq]
    exact h y hy)
  obtain ⟨U,hU,_,hV,hs⟩ := Filter.mem_prod_iff.mp hs
  exact mem_of_superset hU fun u hu y hy => hs ⟨hu,subset_of_mem_nhdsSet hV hy⟩

lemma sign_tube {K : Set Y} (hK : IsCompact K) {x : X} {p : Set ℝ}
    {f : X × Y → ℝ} (ho : IsOpen p)
    (hf : ∀ y ∈ K, ContinuousAt f (x,y)) (hs : ∀ y ∈ K, f (x,y) ∈ p) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ K, f (u,y) ∈ p :=
  tube (p:=fun v => f v ∈ p) hK fun y hy => (hf y hy).eventually (ho.mem_nhds (hs y hy))

lemma rectangle_eventually {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {p : X × ℝ × ℝ → Prop} {f g : X × ℝ × ℝ → ℝ} {x : X}
    (h : ∀ z ∈ Icc a b ×ˢ Icc c d, ∀ᶠ v in 𝓝 (x,z),
      p v ∧ ContinuousAt f v ∧ ContinuousAt g v)
    (hl : ∀ y ∈ Icc c d, f (x,a,y) < 0) (hr : ∀ y ∈ Icc c d, 0 < f (x,b,y))
    (hb : ∀ r ∈ Icc a b, g (x,r,c) < 0) (ht : ∀ r ∈ Icc a b, 0 < g (x,r,d)) :
    ∀ᶠ u in 𝓝 x, ∃ z ∈ Icc a b ×ˢ Icc c d, p (u,z) ∧ f (u,z) = 0 ∧ g (u,z) = 0 := by
  have hleft := sign_tube (f:=fun v : X × ℝ => f (v.1,a,v.2)) isCompact_Icc
    (x:=x) isOpen_Iio (fun y hy =>
      ((h (a,y) ⟨left_mem_Icc.mpr hab,hy⟩).self_of_nhds.2.1.comp
        (f:=fun v : X × ℝ => (v.1,a,v.2)) (by fun_prop))) hl
  have hright := sign_tube (f:=fun v : X × ℝ => f (v.1,b,v.2)) isCompact_Icc
    (x:=x) isOpen_Ioi (fun y hy =>
      ((h (b,y) ⟨right_mem_Icc.mpr hab,hy⟩).self_of_nhds.2.1.comp
        (f:=fun v : X × ℝ => (v.1,b,v.2)) (by fun_prop))) hr
  have hbottom := sign_tube (f:=fun v : X × ℝ => g (v.1,v.2,c)) isCompact_Icc
    (x:=x) isOpen_Iio (fun r hr =>
      ((h (r,c) ⟨hr,left_mem_Icc.mpr hcd⟩).self_of_nhds.2.2.comp
        (f:=fun v : X × ℝ => (v.1,v.2,c)) (by fun_prop))) hb
  have htop := sign_tube (f:=fun v : X × ℝ => g (v.1,v.2,d)) isCompact_Icc
    (x:=x) isOpen_Ioi (fun r hr =>
      ((h (r,d) ⟨hr,right_mem_Icc.mpr hcd⟩).self_of_nhds.2.2.comp
        (f:=fun v : X × ℝ => (v.1,v.2,d)) (by fun_prop))) ht
  filter_upwards [tube (isCompact_Icc.prod isCompact_Icc) h,hleft,hright,hbottom,htop]
    with u hu h₁ h₂ h₃ h₄
  obtain ⟨z,hz,hf,hg⟩ := rectangle (f:=fun z => f (u,z)) (g:=fun z => g (u,z))
    hab hcd (fun z hz => ((hu z hz).2.1.comp (f:=fun y => (u,y)) (by fun_prop)).continuousWithinAt)
      (fun z hz => ((hu z hz).2.2.comp (f:=fun y => (u,y)) (by fun_prop)).continuousWithinAt)
      h₁ h₂ h₃ h₄
  exact ⟨z,hz,(hu z hz).1,hf,hg⟩


end Sharp

end Three

end MMSE
