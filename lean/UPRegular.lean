import UPSetup

/-! # Uniform mass and variation bounds for the two perturbations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

variable {m : ℕ} {d K N A : ℝ} (p : Pattern m d)

lemma one_le (u : ℝ) (hu : u ∈ p.base.S) : 1 ≤ |u| := by
  rcases p.outside u hu with rfl|rfl|h
  · simp
  · simp
  · exact le_trans (by norm_num) h

lemma augmented : ∀ u ∈ insert 0 p.base.S, ∀ v ∈ insert 0 p.base.S, u ≠ v → 1 ≤ |u-v| := by
  intro u hu v hv hn
  rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hv with rfl|hv
  · exact False.elim (hn rfl)
  · simpa using p.one_le v hv
  · simpa using p.one_le u hu
  · exact p.spaced u hu v hv hn

lemma tiny_pos (N : ℝ) : 0 < tiny p.base N :=
  mul_pos (mul_pos (by norm_num) (p.base.pos 1 p.pos)) (Real.exp_pos _)

lemma tiny_zero : Tendsto (tiny p.base) atTop (𝓝 0) := by
  simpa only [tiny,mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * p.base.w 1))

def variationCost := (2 * p.base.w 1) * (∑ u ∈ insert 0 p.base.S, (1 + |p.v u|))

lemma variation_limits :
    ∀ᶠ N : ℝ in atTop,
    (p.left N).variation (p.right N) ≤ p.variationCost * Real.exp (-N) ∧
    (p.right N).variation p.base ≤ p.variationCost * Real.exp (-N) := by
  filter_upwards [p.change] with N h
  obtain ⟨hl,hr,hw,hv,_⟩ := h
  have H : p.variationCost * Real.exp (-N) =
      ∑ u ∈ insert 0 p.base.S, tiny p.base N * (1+|p.v u|) := by
    rw [variationCost,← Finset.mul_sum,tiny]
    ring
  have hs : p.base.S ⊆ insert 0 p.base.S := Finset.subset_insert _ _
  rw [Cloud.variation,Cloud.variation,hl,hr,Finset.union_eq_left.mpr hs,Finset.union_idempotent,H]
  have ht := p.tiny_pos N
  constructor
  · refine Finset.sum_le_sum fun u _ => ?_
    have hu : |if u = 0 then tiny p.base N else 0| ≤ tiny p.base N := by
      split <;> simp [abs_of_pos ht,ht.le]
    rw [hw,hv,add_sub_add_left_eq_sub,mul_add,mul_one]
    refine (abs_sub _ _).trans (add_le_add hu ?_)
    rw [abs_mul,abs_of_pos ht]
  · refine (Finset.sum_le_sum_of_subset_of_nonneg hs
      (f:=fun u => |(p.right N).w u - p.base.w u|) (fun _ _ _ => abs_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun u _ => ?_
    rw [hv,add_sub_cancel_left,abs_mul,abs_of_pos ht]
    gcongr
    linarith


theorem regular : ∃ C : ℝ, 16 ≤ C ∧ p.base.Controlled C ∧
    ∀ᶠ N : ℝ in atTop, (p.left N).Controlled (N+C) ∧ (p.right N).Controlled C ∧
      (p.left N).Spaced 1 ∧ (p.right N).Spaced 1 ∧
      (p.left N).variation (p.right N) ≤ C * Real.exp (-N) ∧
      (p.right N).variation p.base ≤ C * Real.exp (-N) := by
  have ha : ∀ᶠ C : ℝ in atTop, ∀ u ∈ p.base.S, Real.exp (-C) < p.base.w u := by
    exact p.base.S.eventually_all.mpr fun u hu =>
      Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (p.base.pos u hu))
  obtain ⟨C,hC,hD,hmin⟩ := ((eventually_ge_atTop (16:ℝ)).and
    ((eventually_ge_atTop p.variationCost).and ha)).exists
  have hw : ∀ᶠ N : ℝ in atTop, ∀ u ∈ p.base.S, Real.exp (-C) ≤
      p.base.w u + tiny p.base N * p.v u := by
    refine p.base.S.eventually_all.mpr fun u hu => ?_
    have ht := (p.tiny_zero.mul_const (p.v u)).const_add (p.base.w u)
    rw [zero_mul,add_zero] at ht
    exact ht.eventually (le_mem_nhds (hmin u hu))
  refine ⟨C,hC,⟨by rw [p.unit]; norm_num, fun u hu => (hmin u hu).le⟩,?_⟩
  filter_upwards [p.change,p.variation_limits,eventually_ge_atTop (0:ℝ),hw,
    p.tiny_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with N h hv hN he ht
  obtain ⟨hl,hr,hw,hv',hlm,hrm,_⟩ := h
  have hd := mul_le_mul_of_nonneg_right hD (Real.exp_pos (-N)).le
  refine ⟨⟨by rw [hlm]; linarith,?_⟩,⟨by rw [hrm]; linarith,?_⟩,?_,?_,
    hv.1.trans hd,hv.2.trans hd⟩
  · intro u hu
    rw [hl] at hu
    rw [hw]
    have ht' := p.tiny_pos N
    rcases Finset.mem_insert.mp hu with rfl|hu
    · rw [if_pos rfl,neg_add_rev,Real.exp_add]
      have hz : 0 ∉ p.base.S := by
        intro h
        exact (show ¬ (1:ℝ) ≤ |(0:ℝ)| by norm_num) (p.one_le _ h)
      rw [p.base.off _ hz,zero_add,tiny]
      exact mul_le_mul_of_nonneg_right (by linarith [hmin 1 p.pos,Real.exp_pos (-C)])
        (Real.exp_pos _).le
    refine le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity))
    exact (Real.exp_le_exp.mpr (by linarith : -(N+C) ≤ -C)).trans (hmin u hu).le
  · intro u hu
    rw [hr] at hu
    rw [hv']
    exact he u hu
  · rw [Cloud.Spaced,hl]
    exact p.augmented
  · rw [Cloud.Spaced,hr]
    exact p.spaced

end Pattern

end Inverse

end MMSE
