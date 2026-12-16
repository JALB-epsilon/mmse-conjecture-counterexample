import AZBranch

/-! # Choosing the two pairs of opposite signs -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design

variable {x : Nine} {t : Six} {z₀ : Params}
    {A : Chart first z₀} {B : Chart Design.second z₀} {f : Request → Coords}
    {a b e : ℝ}

def regionSigns (A : Chart first z₀) (B : Chart Design.second z₀)
    (f : Request → Coords) (a b : ℝ) (v : Request) :=
  Meets A B f v ∧ discrepancy A B (f v) a < 0 ∧ 0 < discrepancy A B (f v) b

lemma sign_width {p : Coords → Prop} (hp : ∀ᶠ z in 𝓝 (f (0,t,0)), p z) (ha : 0 < a) (hab : a < b)
    (hm : ∀ᶠ v in 𝓝 ((0:ℝ),t,(0:ℝ)), Meets A B f v)
    (hl : discrepancy A B (f (0,t,0)) a < 0) (hr : 0 < discrepancy A B (f (0,t,0)) b) :
    ∃ e > 0, ∀ y ∈ Icc (-e) e, ∀ᶠ v in 𝓝 ((0:ℝ),t,y), regionSigns A B f a b v ∧ p (f v) := by
  have hf := hm.self_of_nhds
  have hs (s : ℝ) (hs : 0 < s) :
      ContinuousAt (fun v => discrepancy A B (f v) s) ((0:ℝ),t,(0:ℝ)) :=
    (discrepancy_continuous hf.fit.good hs).comp (f:=fun v => (f v,s))
      (hf.cont.prodMk_nhds continuousAt_const)
  have hv : ∀ᶠ v in 𝓝 ((0:ℝ),t,(0:ℝ)), regionSigns A B f a b v :=
    hm.and (((hs a ha).eventually (gt_mem_nhds hl)).and
      ((hs b (ha.trans hab)).eventually (lt_mem_nhds hr)))
  have ht : Tendsto (fun y : ℝ => ((0:ℝ),t,y)) (𝓝 0) (𝓝 ((0:ℝ),t,(0:ℝ))) := by
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  obtain ⟨e,he,hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (ht.eventually (hv.and (hf.cont.eventually hp)).eventually_nhds)
  exact ⟨e,he,fun y hy => hh (by simpa [Metric.mem_closedBall,Real.dist_eq,abs_le] using hy)⟩

lemma sign_far (ha : 0 < a) (he : 0 < e)
    (h : ∀ y ∈ Icc (-e) e, ∀ᶠ v in 𝓝 ((0:ℝ),t,y), regionSigns A B f a b v) :
    ∃ R > (1:ℝ), ∀ r ∈ Icc a b,
      discrepancy A B (f (0,t,-e)) (r*R) < 0 ∧ 0 < discrepancy A B (f (0,t,e)) (r*R) := by
  have hl := (h (-e) (left_mem_Icc.mpr (by linarith))).self_of_nhds.1
  have hr := (h e (right_mem_Icc.mpr (by linarith))).self_of_nhds.1
  have h₁ := hl.fit.signs.2 (by rw [hl.gap]; simpa using he)
  have h₂ := hr.fit.signs.1 (by rw [hr.gap]; exact neg_lt_zero.mpr he)
  obtain ⟨s,hs⟩ := eventually_atTop.1 (h₁.and h₂)
  obtain ⟨R,hR⟩ := exists_gt (max (1:ℝ) (s/a))
  obtain ⟨hR₁,hR₂⟩ := max_lt_iff.mp hR
  refine ⟨R,hR₁,fun r hr => hs _ ?_⟩
  rw [div_lt_iff₀ ha,mul_comm] at hR₂
  exact hR₂.le.trans (mul_le_mul_of_nonneg_right hr.1 ((show (0:ℝ) < 1 by norm_num).trans hR₁).le)


end Sharp

end Three

end MMSE
