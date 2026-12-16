import MLocalHeat
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Recovering an even analytic factor from an arbitrary unbounded sequence -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {F G : ℝ → ℝ} {s t r a T C D : ℝ}

lemma heat_exclusion (hD : 0 < D) (hi : ∀ s > 0, Integrable (warm F s))
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), F t ≤ 0 ∧ (0 < t → F t < 0))
    (he : ∃ᶠ s : ℝ in atTop, |∫ t, warm F s t| ≤ C*Real.exp (-s*D)) : False := by
  have hm (s : ℝ) : warm (-F) s = - warm F s := by ext; simp [warm]
  refine heat_contradiction (F:=-F) (C:=C) hD (fun s hs => ?_) ?_ ?_
  · rw [hm]; exact (hi s hs).neg
  · filter_upwards [h] with t ht using ⟨neg_nonneg.mpr ht.1,fun h' => neg_pos.mpr (ht.2 h')⟩
  simpa only [hm,Pi.neg_apply,integral_neg,abs_neg] using he

def weightedWave (a : ℝ) (G : ℝ → ℝ) (t : ℝ) := kappa (t/a)*G t

lemma analytic_test (hD : 0 < D) (ha : AnalyticAt ℝ G 0) (hev : ∀ t, G (-t) = G t)
    (hi : ∀ s > 0, Integrable (warm (weightedWave a G) s))
    (he : ∃ᶠ s : ℝ in atTop, |∫ t, warm (weightedWave a G) s t| ≤ C*Real.exp (-s*D)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), G t = 0 := by
  by_contra hn
  obtain ⟨n,g,hg,hg0,hl⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have ht : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto
  have hgo := hg.continuousAt.tendsto.comp ht
  have hk : ∀ᶠ t : ℝ in 𝓝 0, 0 < kappa (t/a) := by
    have hq : Continuous (fun t : ℝ => kappa (t/a)) :=
      kappa_cont.comp (continuous_id.div_const a)
    exact hq.continuousAt.eventually (lt_mem_nhds (by simp [kappa_pos] : 0 < kappa ((0:ℝ)/a)))
  have hab (t : ℝ) : G |t| = G t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,hev]
  rcases lt_or_gt_of_ne hg0 with hg0|hg0
  · apply heat_exclusion hD hi _ he
    filter_upwards [hk,ht.eventually hl,hgo.eventually (gt_mem_nhds hg0)] with t hu hv hw
    change g |t| < 0 at hw
    rw [weightedWave,←hab t,hv,smul_eq_mul,sub_zero]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hu.le (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (abs_nonneg _) _) hw.le),fun h => mul_neg_of_pos_of_neg hu
        (mul_neg_of_pos_of_neg (pow_pos (abs_pos.mpr h.ne') _) hw)⟩
  apply heat_contradiction hD hi _ he
  filter_upwards [hk,ht.eventually hl,hgo.eventually (lt_mem_nhds hg0)] with t hu hv hw
  change 0 < g |t| at hw
  rw [weightedWave,←hab t,hv,smul_eq_mul,sub_zero]
  exact ⟨mul_nonneg hu.le (mul_nonneg (pow_nonneg (abs_nonneg _) _) hw.le),
    fun h => mul_pos hu (mul_pos (pow_pos (abs_pos.mpr h.ne') _) hw)⟩


end MMSE
