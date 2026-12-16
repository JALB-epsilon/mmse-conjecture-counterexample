import HCTDecay

/-! # The first nonzero germ of a Laplace density -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace High

namespace Watson

variable {r : ℝ → ℝ}

/-- A first right germ after all cancellations below its location. -/
structure Leading (r : ℝ → ℝ) where
  H : ℝ
  nonneg : 0 ≤ H
  below : ∀ᵐ u : ℝ, u ≤ H → r u = 0
  d : ℝ
  pos : 0 < d
  j : ℕ
  k : ℝ → ℝ
  bounded : ∃ C : ℝ, ∀ t, ‖k t‖ ≤ C
  cont : ContinuousAt k 0
  meas : Measurable k
  ne : k 0 ≠ 0
  eq : ∀ t : ℝ, 0 < t →
    t * (Iio (H+d^2)).indicator r (H+t^2) = t^j * k t

private def belowZero (r : ℝ → ℝ) (a : ℝ) := ∀ᵐ u : ℝ, u < a → r u = 0

private lemma first_location (hNeg : ∀ u < 0, r u = 0) (hn : ¬ ∀ᵐ u : ℝ, r u = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ (∀ᵐ u : ℝ, u ≤ H → r u = 0) ∧
      ∀ d : ℝ, 0 < d → ¬ belowZero r (H+d^2) := by
  let S := {b : ℝ | 0 ≤ b ∧ ¬ belowZero r b}
  have hS : S.Nonempty := by
    by_contra he
    apply hn
    have hall : ∀ᵐ u : ℝ, ∀ n : ℕ, u < (n : ℝ) → r u = 0 := by
      apply ae_all_iff.mpr
      intro n
      change belowZero r n
      by_contra h
      exact he ⟨n, Nat.cast_nonneg n, h⟩
    filter_upwards [hall] with u hu
    obtain ⟨n, hn⟩ := exists_nat_gt u
    exact hu n hn
  have hb : BddBelow S := ⟨0, fun _ h => h.1⟩
  let H := sInf S
  have hH : 0 ≤ H := le_csInf hS (fun _ h => h.1)
  refine ⟨H, hH, ?_, ?_⟩
  · have hq (q : ℝ) (hq : q < H) : belowZero r q := by
      by_cases hp : 0 ≤ q
      · by_contra h
        exact hq.not_ge (csInf_le hb (show q ∈ S from ⟨hp, h⟩))
      exact ae_of_all _ (fun u hu => hNeg u (hu.trans (lt_of_not_ge hp)))
    have hall : ∀ᵐ u : ℝ, ∀ q : ℚ, (q : ℝ) < H → u < q → r u = 0 := by
      apply ae_all_iff.mpr
      intro q
      by_cases h : (q : ℝ) < H
      · filter_upwards [hq q h] with u hu _
        exact hu
      exact ae_of_all _ (fun _ h' => (h h').elim)
    filter_upwards [hall, Measure.ae_ne volume H] with u hu hne hle
    obtain ⟨q, huq, hqH⟩ := exists_rat_btwn (lt_of_le_of_ne hle hne)
    exact hu q hqH huq
  · intro d hd hz
    have h : sInf S < H+d^2 := lt_add_of_pos_right _ (by positivity)
    obtain ⟨b, hmem, hlt⟩ := exists_lt_of_csInf_lt hS h
    apply hmem.2
    filter_upwards [hz] with u hu h
    exact hu (h.trans hlt)

private lemma nonzero_germ {H : ℝ}
    (hb : ∀ᵐ u : ℝ, u ≤ H → r u = 0)
    (hn : ∀ d : ℝ, 0 < d → ¬ belowZero r (H+d^2)) {g : ℝ → ℝ}
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, t * r (H+t^2) = g t) :
    ¬ ∀ᶠ t : ℝ in 𝓝 0, g t = 0 := by
  intro hzero
  obtain ⟨d, hd, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and (hzero.filter_mono nhdsWithin_le_nhds))
  apply hn d hd
  filter_upwards [hb] with u hu hlt
  rcases le_or_gt u H with hle | hgt
  · exact hu hle
  have hp : 0 < u-H := sub_pos.mpr hgt
  have hsq : √(u-H) ∈ Ioo 0 d :=
    ⟨Real.sqrt_pos.mpr hp, (Real.sqrt_lt hp.le (le_of_lt hd)).mpr (by linarith)⟩
  have heq := (h hsq).1.trans (h hsq).2
  rw [Real.sq_sqrt hp.le, add_sub_cancel] at heq
  exact (mul_eq_zero.mp heq).resolve_left (Real.sqrt_pos.mpr hp).ne'

/-- The essential lower edge determines a genuine half-power term. -/
lemma nonempty_leading (hNeg : ∀ u < 0, r u = 0)
    (hlocal : ∀ a : ℝ, 0 ≤ a → ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, t * r (a+t^2) = g t)
    (hn : ¬ ∀ᵐ u : ℝ, r u = 0) : Nonempty (Leading r) := by
  obtain ⟨H, hH, hb, hu⟩ := first_location hNeg hn
  obtain ⟨g, hg, he⟩ := hlocal H hH
  obtain ⟨j, k, hk, hne, heq⟩ :=
    hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (nonzero_germ hb hu he)
  obtain ⟨d₁, hd₁, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and (heq.filter_mono nhdsWithin_le_nhds))
  obtain ⟨d₂, hd₂, h₂⟩ := nhds_basis_closedBall.mem_iff.mp hk.eventually_analyticAt
  let d := min d₁ d₂
  have hd : 0 < d := lt_min hd₁ hd₂
  have hc : ContinuousOn k (Icc 0 d) := by
    intro t ht
    have hm : t ∈ closedBall (0 : ℝ) d₂ := by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans (min_le_right _ _)
    exact (h₂ hm).continuousAt.continuousWithinAt
  let clip (t : ℝ) := min d (max 0 t)
  have hclip (t : ℝ) : clip t ∈ Icc 0 d :=
    ⟨le_min hd.le (le_max_left _ _), min_le_left _ _⟩
  have hcomp : Continuous (k ∘ clip) := hc.comp_continuous (by unfold clip; fun_prop) hclip
  let K := (Iio d).indicator (k ∘ clip)
  refine ⟨⟨H, hH, hb, d, hd, j, K, ?_, ?_, hcomp.measurable.indicator measurableSet_Iio,
    ?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨C, fun t => ?_⟩
    by_cases ht : t ∈ Iio d
    · rw [show K t = k (clip t) from indicator_of_mem ht _]
      exact hC _ (hclip t)
    rw [show K t = 0 from indicator_of_notMem ht _, norm_zero]
    exact (norm_nonneg _).trans (hC _ (hclip t))
  · refine hcomp.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hd] with t ht
    exact (indicator_of_mem ht _).symm
  · simpa only [K, indicator_of_mem (show 0 ∈ Iio d from hd), Function.comp_apply,
      clip, max_self, min_eq_right hd.le] using hne
  · intro t ht
    rcases lt_or_ge t d with htd | htd
    · have hmem : H+t^2 ∈ Iio (H+d^2) :=
        add_lt_add_right (by nlinarith : t^2 < d^2) H
      have htk := h₁ (show t ∈ Ioo 0 d₁ from ⟨ht, htd.trans_le (min_le_left _ _)⟩)
      unfold K
      rw [indicator_of_mem hmem, indicator_of_mem (show t ∈ Iio d from htd),
        Function.comp_apply, show clip t = t from by
          unfold clip
          rw [max_eq_right ht.le, min_eq_right htd.le]]
      simpa only [sub_zero, smul_eq_mul] using htk.1.trans htk.2
    have hmem : H+t^2 ∉ Iio (H+d^2) := not_lt.mpr
      (add_le_add_right (pow_le_pow_left₀ hd.le htd 2) H)
    unfold K
    rw [indicator_of_notMem hmem, indicator_of_notMem (show t ∉ Iio d from not_lt.mpr htd),
      mul_zero, mul_zero]

end Watson

end High

end MMSE
