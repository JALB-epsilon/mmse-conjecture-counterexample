import HBSetup

/-! # Partitioning a real integral at its consecutive support points -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Horizon

namespace GapReduction

variable {S : Finset ℝ} {w : ℝ → ℝ} {p q c ε x z t l r L s : ℝ}

variable {F : ℝ → ℝ → ℝ}

lemma reflect_tail (f : ℝ → ℝ) (p : ℝ) :
    (∫ y in Ioi (0:ℝ), f (p-y)) = ∫ t in Iic p, f t := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Iio, ← integral_sub_left_eq_self ((Iio p).indicator f)
      volume p]
  refine integral_congr_ae <| ae_of_all _ fun y => ?_
  simp [indicator, sub_lt_self_iff]

lemma move_tail (f : ℝ → ℝ) (p : ℝ) :
    (∫ y in Ioi (0:ℝ), f (p+y)) = ∫ t in Ioi p, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi p).indicator f) p]
  refine integral_congr_ae <| ae_of_all _ fun y => ?_
  simp [indicator]

lemma reflect_half (f : ℝ → ℝ) (p : ℝ) (h : 0 ≤ L) :
    (∫ y in Ioc (0:ℝ) L, f (p-y)) = ∫ t in Ioc (p-L) p, f t := by
  rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_comp_sub_left, sub_zero,
    intervalIntegral.integral_of_le (sub_le_self _ h)]

lemma move_half (f : ℝ → ℝ) (p : ℝ) (h : 0 ≤ L) :
    (∫ y in Ioc (0:ℝ) L, f (p+y)) = ∫ t in Ioc p (p+L), f t := by
  rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_comp_add_left, add_zero,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right h)]

lemma join_at (hi : ∀ s ≥ 1, Integrable (F s)) (hl : l ≤ c) (hr : c ≤ r)
    (left : Expand (fun s => √s * ∫ t in Ioc l c, F s t))
    (right : Expand (fun s => √s * ∫ t in Ioc c r, F s t)) :
    Expand (fun s => √s * ∫ t in Ioc l r, F s t) := by
  refine (left.add right).congr fun s hs => ?_
  dsimp only
  rw [← mul_add, ← intervalIntegral.integral_of_le hl, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_add_adjacent_intervals (hi s hs).intervalIntegrable
      (hi s hs).intervalIntegrable, intervalIntegral.integral_of_le (hl.trans hr)]

lemma join_gaps (hi : ∀ s ≥ 1, Integrable (F s)) (hne : S.Nonempty)
    (gaps : ∀ l ∈ S, ∀ r ∈ S, l < r → (∀ i ∈ S, i ≤ l ∨ r ≤ i) →
      Expand (fun s => √s * ∫ t in Ioc l r, F s t)) :
    Expand (fun s => √s * ∫ t in Ioc (S.min' hne) (S.max' hne), F s t) := by
  induction S using Finset.induction_on_max with
  | h0 => simp at hne
  | step r S hr ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      simpa using (Expand.zero : Expand (fun _ => (0:ℝ)))
    have hmin := S.min'_mem h
    have hmax := S.max'_mem h
    rw [Finset.min'_insert _ _ h, Finset.max'_insert _ _ h,
      min_eq_right (hr _ hmin).le, max_eq_left (hr _ hmax).le]
    refine join_at hi (S.min'_le_max' h) (hr _ hmax).le (ih h ?_)
      (gaps _ (Finset.mem_insert_of_mem hmax) _ (Finset.mem_insert_self _ _) (hr _ hmax) ?_)
    · intro l hl u hu hlu hempty
      apply gaps l (Finset.mem_insert_of_mem hl) u (Finset.mem_insert_of_mem hu) hlu
      intro i hii
      rcases Finset.mem_insert.mp hii with rfl|hi'
      · exact Or.inr (hr u hu).le
      exact hempty i hi'
    intro i hii
    rcases Finset.mem_insert.mp hii with rfl|hi'
    · exact Or.inr le_rfl
    exact Or.inl (S.le_max' _ hi')

lemma join_all (hi : ∀ s ≥ 1, Integrable (F s)) (hl : l ≤ r)
    (left : Expand (fun s => √s * ∫ t in Iic l, F s t))
    (gaps : Expand (fun s => √s * ∫ t in Ioc l r, F s t))
    (right : Expand (fun s => √s * ∫ t in Ioi r, F s t)) :
    Expand (fun s => √s * ∫ t, F s t) := by
  refine ((left.add gaps).add right).congr fun s hs => ?_
  dsimp only
  rw [← mul_add, ← mul_add, ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (hi s hs).integrableOn (hi s hs).integrableOn, Iic_union_Ioc_eq_Iic hl,
    ← integral_add_compl (s := Iic r) measurableSet_Iic (hi s hs), compl_Iic]

end GapReduction

end Horizon

end MMSE
