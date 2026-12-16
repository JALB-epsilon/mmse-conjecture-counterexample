import HCAAnalytic

/-! # Decay, analytic continuation and intersections -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace High

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Exponential decay dominates every fixed power of the square root. -/
lemma sqrt_power_decay (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun s : ℝ => (√s)^j * Real.exp (-b*s)) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => s^j * Real.exp (-b*s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j b hb
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hp : 0 ≤ s := zero_le_one.trans hs
  have hle : √s ≤ s := Real.sqrt_le_iff.mpr ⟨hp, by nlinarith⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle _)
    (Real.exp_pos _).le

lemma finite_decay (hμ : μ.support.Finite) (j : ℕ) :
    Tendsto (fun s : ℝ => (√s)^j * mmse μ s) atTop (𝓝 0) := by
  obtain ⟨d, hd, hgap⟩ := finite_separated hμ.coe_toFinset.symm
  have ht := (sqrt_power_decay j (show 0 < d^2/8 by positivity)).const_mul (tailMass d)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun s =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (mmse_nonneg μ _)) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [mul_left_comm, neg_mul, mul_comm (d^2/8), ← neg_mul]
  exact mul_le_mul_of_nonneg_left (hgap.upper (finite_second hμ) hd hs)
    (pow_nonneg (Real.sqrt_nonneg _) _)

/-- The first nonzero exponential rate for a difference of finite-input MMSEs is positive. -/
lemma positive_height (hμ : μ.support.Finite) (hν : ν.support.Finite)
    {H c : ℝ} {j : ℕ} (hH : 0 ≤ H) (hc : c ≠ 0)
    (hl : Tendsto (fun s : ℝ => (√s)^j * Real.exp (s*H) * (mmse μ s - mmse ν s))
      atTop (𝓝 c)) : 0 < H := by
  rcases hH.eq_or_lt with h | h
  · subst H
    have h₀ := (finite_decay hμ j).sub (finite_decay hν j)
    rw [sub_zero] at h₀
    simp only [mul_zero, Real.exp_zero, mul_one, mul_sub] at hl
    exact (hc (tendsto_nhds_unique hl h₀)).elim
  exact h

private lemma analytic_mmse (hμ : μ.support.Finite) :
    AnalyticOnNhd ℝ (mmse μ) (Ioi 0) :=
  fun _ hs => finite_analytic hμ hs

lemma eq_of_tail (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (ht : ∀ᶠ s : ℝ in atTop, mmse μ s = mmse ν s) :
    EqOn (mmse μ) (mmse ν) (Ioi 0) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp ht
  obtain ⟨x, hx⟩ := exists_gt (max b 0)
  have h : mmse μ =ᶠ[𝓝 x] mmse ν := by
    filter_upwards [Ioi_mem_nhds ((le_max_left _ _).trans_lt hx)] with y hy
    exact hb y (le_of_lt hy)
  exact (analytic_mmse hμ).eqOn_of_preconnected_of_frequently_eq (analytic_mmse hν)
    isPreconnected_Ioi (show x ∈ Ioi 0 from (le_max_right _ _).trans_lt hx)
    (h.filter_mono nhdsWithin_le_nhds).frequently

/-- Finitely supported inputs with separated upper tails have finitely many crossings. -/
theorem finite_intersections (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (hn : ¬ congruent μ ν) (ht : ∀ᶠ s : ℝ in atTop, mmse μ s ≠ mmse ν s) :
    {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Finite := by
  have hne : ∀ᶠ s : ℝ in 𝓝[>] 0, mmse μ s ≠ mmse ν s :=
    not_frequently.mp (mt (Low.near_zero hμ hν) hn)
  obtain ⟨a, ha, ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hne
  obtain ⟨b, hb⟩ := eventually_atTop.mp ht
  let S := {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}
  have hsub : S ⊆ Icc a b := by
    intro s hs
    exact ⟨le_of_not_gt (fun h => ha' (show s ∈ Ioo 0 a from ⟨hs.1, h⟩) hs.2),
      le_of_not_gt (fun h => hb s h.le hs.2)⟩
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    isCompact_Icc hsub
  have hfreq : ∃ᶠ s : ℝ in 𝓝[≠] x, s ∈ S := frequently_iff_neBot.mpr hacc
  have he := (analytic_mmse hμ).eqOn_of_preconnected_of_frequently_eq (analytic_mmse hν)
    isPreconnected_Ioi (show x ∈ Ioi 0 from lt_of_lt_of_le ha hx.1)
    (hfreq.mono (fun _ hs => hs.2))
  exact hb (max b 1) (le_max_left _ _)
    (he (show max b 1 ∈ Ioi 0 from zero_lt_one.trans_le (le_max_right b 1)))

end High

end MMSE
