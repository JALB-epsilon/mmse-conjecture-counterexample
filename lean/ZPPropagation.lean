import ZPTaylor

/-! # Propagation of bounds through the connected region -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

/-- A common exponential bound for the primitive coefficients on a set. -/
def Bound (F : ℂ → ℂ → ℂ) (V : Set ℂ) : Prop :=
  ∃ B > 0, ∃ C > 0, ∀ z ∈ V, ∀ n : ℕ, ‖prim F n z‖ ≤ C * B^n

variable {F : ℂ → ℂ → ℂ} {U V W : Set ℂ} {w : ℂ} {d e C : ℝ}

lemma enlarge {a C B D E : ℝ} {n : ℕ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : a ≤ C * B^n) (hc : C ≤ D) (hb : B ≤ E) : a ≤ D * E^n :=
  h.trans (mul_le_mul hc (pow_le_pow_left₀ hB hb _) (pow_nonneg hB _) (hC.trans hc))

lemma Bound.mono (h : Bound F V) (hs : W ⊆ V) : Bound F W := by
  obtain ⟨B,hB,D,hD,h⟩ := h
  exact ⟨B,hB,D,hD,fun z hz => h z (hs hz)⟩

lemma Bound.union (h : Bound F V) (h' : Bound F W) : Bound F (V ∪ W) := by
  obtain ⟨B,hB,D,hD,h⟩ := h
  obtain ⟨E,hE,C,hC,g⟩ := h'
  refine ⟨max B E,by positivity,max D C,by positivity,fun z hz n => ?_⟩
  rcases hz with hz | hz
  · exact enlarge hD.le hB.le (h z hz n) (le_max_left _ _) (le_max_left _ _)
  · exact enlarge hC.le hE.le (g z hz n) (le_max_right _ _) (le_max_right _ _)

lemma Region.expand (H : Region F U) (hr : ∀ n, Regular F n)
    (hV : V ⊆ U) (h : Disk F V d C) (hd : 0 < d) (hC : 0 < C)
    (he : 0 < e) (he' : e ≤ 1) (hW : closedBall w e ⊆ V)
    (hb : Bound F {w}) : Bound F (closedBall w (e/2)) := by
  obtain ⟨B,hB,D,hD,hb⟩ := hb
  obtain ⟨K,hK,hk⟩ := H.grow (hW.trans hV) hr he he'
    (show 0 < max B d⁻¹ by positivity) (show 0 < max D C by positivity)
    (fun n => enlarge hD.le hB.le (hb w rfl n) (le_max_left _ _) (le_max_left _ _))
    (fun n z hz => enlarge hC.le (inv_nonneg.mpr hd.le) (h.bound hd (hW hz) n)
      (le_max_right _ _) (le_max_right _ _))
  exact ⟨max B d⁻¹,by positivity,K,hK,hk⟩

private lemma Region.transfer (H : Region F U) (hr : ∀ n, Regular F n)
    (x : ℂ) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[U] x, (Bound F {x} → Bound F {y}) ∧ (Bound F {y} → Bound F {x}) := by
  obtain ⟨d,hd,hd',hU,C,hC,h⟩ := H.disk hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos (half_pos hd)))]
    with y hy
  have hY : closedBall y (d/2) ⊆ closedBall x d :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hy])
  constructor
  · intro hX
    apply (H.expand hr hU h hd hC hd hd' (Subset.refl _) hX).mono
    exact singleton_subset_iff.mpr (closedBall_subset_closedBall (by linarith : d/2/2 ≤ d/2) hy)
  · intro hb
    apply (H.expand hr hU h hd hC (half_pos hd) (by linarith) hY hb).mono
    exact singleton_subset_iff.mpr (mem_closedBall_comm.mp hy)

lemma Region.point_bound (H : Region F U) (hr : ∀ n, Regular F n)
    (he : ∀ s z, F s (-z) = F s z) (hc : IsPreconnected U) (hw : w ∈ U) : Bound F {w} := by
  apply hc.induction₂' (fun x y => Bound F {x} → Bound F {y}) (H.transfer hr)
    (fun _ _ _ _ _ _ h g => g ∘ h) H.zero hw
  exact ⟨1,one_pos,1,one_pos,by simp [prim_zero he]⟩

theorem Region.compact_bound (H : Region F U) (hr : ∀ n, Regular F n)
    (he : ∀ s z, F s (-z) = F s z) (hc : IsPreconnected U)
    (hV : V ⊆ U) (hk : IsCompact V) : Bound F V := by
  refine hk.induction_on (p := Bound F) ⟨1,one_pos,1,one_pos,by simp⟩
    (fun _ _ h g => g.mono h) (fun _ _ h g => h.union g) ?_
  intro x hx
  obtain ⟨d,hd,hd',hU,C,hC,h⟩ := H.disk (hV hx)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos hd)),
    H.expand hr hU h hd hC hd hd' (Subset.refl _) (H.point_bound hr he hc (hV hx))⟩

end Primitive

end Low

end MMSE
