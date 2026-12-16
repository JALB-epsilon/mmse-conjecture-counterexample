import MAccuracy

/-! # An exponential test for the sign of a local heat integral -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {F G : ℝ → ℝ} {s t r a T C D : ℝ}

def warm (F : ℝ → ℝ) (s t : ℝ) := heat s t*F t

lemma heat_positive (s t : ℝ) : 0 < heat s t := Real.exp_pos _

lemma local_mass (hr : 0 < r) (hi : Integrable (warm F 1))
    (h : ∀ t, |t| < 4*r → 0 ≤ F t ∧ (0 < t → 0 < F t)) :
    0 < ∫ t, (Ioo 0 r).indicator (warm F 1) t := by
  have hp (t : ℝ) (ht : t ∈ Ioo 0 r) : 0 < (Ioo 0 r).indicator (warm F 1) t := by
    rw [indicator_of_mem ht,warm]
    exact mul_pos (heat_positive _ _) ((h t (by rw [abs_of_pos ht.1];linarith [ht.2])).2 ht.1)
  have hn : 0 ≤ (Ioo 0 r).indicator (warm F 1) := by
    intro t
    by_cases ht : t ∈ Ioo 0 r
    · exact (hp t ht).le
    rw [indicator_of_notMem ht];exact le_rfl
  rw [integral_pos_iff_support_of_nonneg hn (hi.indicator measurableSet_Ioo)]
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo,sub_zero];exact ENNReal.ofReal_pos.mpr hr)
    (measure_mono (show Ioo 0 r ⊆ Function.support _ from fun t ht => (hp t ht).ne'))

lemma heat_local (hs : 2 ≤ s) (ht : t ∈ Ioo 0 r) :
    Real.exp (-s*r^2)*heat 1 t ≤ heat s t := by
  rw [heat,heat,←Real.exp_add,Real.exp_le_exp]
  nlinarith [ht.1,ht.2,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.1.le ht.2.le 2) (show 0 ≤ s by linarith),sq_nonneg t]

lemma heat_tail (hr : 0 < r) (hs : 2 ≤ s) (ht : 4*r ≤ |t|) :
    heat s t ≤ Real.exp (-s*(2*r^2))*heat 1 t := by
  rw [heat,heat,←Real.exp_add,Real.exp_le_exp]
  have hq := pow_le_pow_left₀ (by positivity) ht 2
  rw [sq_abs] at hq
  nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ s-1 by linarith),
    mul_nonneg (show 0 ≤ s-2 by linarith) (sq_nonneg r),sq_nonneg r]

lemma local_estimate (hr : 0 < r) (hs : 2 ≤ s)
    (h : ∀ t, |t| < 4*r → 0 ≤ F t ∧ (0 < t → 0 < F t)) (t : ℝ) :
    Real.exp (-s*r^2)*(Ioo 0 r).indicator (warm F 1) t ≤
      warm F s t + Real.exp (-s*(2*r^2))*|warm F 1 t| := by
  have hh := mul_nonneg (Real.exp_pos (-s*(2*r^2))).le (abs_nonneg (warm F 1 t))
  by_cases ht : t ∈ Ioo 0 r
  · apply le_add_of_le_of_nonneg _ hh
    rw [indicator_of_mem ht,warm,warm,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (heat_local hs ht)
      (h t (by rw [abs_of_pos ht.1];linarith [ht.2])).1
  rw [indicator_of_notMem ht,mul_zero]
  by_cases hv : |t| < 4*r
  · exact add_nonneg (mul_nonneg (heat_positive _ _).le (h t hv).1) hh
  have hv' : |warm F s t| ≤ Real.exp (-s*(2*r^2))*|warm F 1 t| := by
    rw [warm,warm,abs_mul,abs_mul,abs_of_pos (heat_positive _ _),
      abs_of_pos (heat_positive _ _),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (heat_tail hr hs (not_lt.mp hv)) (abs_nonneg _)
  linarith [neg_le_abs (warm F s t)]


lemma heat_witness (hD : 0 < D) (hi : ∀ s > 0, Integrable (warm F s))
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ F t ∧ (0 < t → 0 < F t)) (C : ℝ) :
    ∀ᶠ s : ℝ in atTop, C*Real.exp (-s*D) < ∫ t, warm F s t := by
  obtain ⟨ε,hε,hg⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (show 0 < ε/4 by positivity)
    (Real.sqrt_pos.mpr hD))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr'
  have hd : r^2 < D := by nlinarith [Real.sq_sqrt hD.le]
  have hp (t : ℝ) (ht : |t| < 4*r) := hg (y:=t) (by rw [Real.dist_eq,sub_zero];linarith)
  have hw := hi 1 one_pos
  let J := (Ioo 0 r).indicator (warm F 1)
  have hl : 0 < ∫ t, J t := local_mass hr hw hp
  filter_upwards [eventually_ge_atTop (2:ℝ),rate_compare (half_pos hl) hd C,
    rate_compare (half_pos hl) (show r^2 < 2*r^2 by nlinarith)
      (∫ t, |warm F 1 t|)] with s hs hc ht
  have hle := integral_mono ((hw.indicator measurableSet_Ioo).const_mul (Real.exp (-s*r^2)))
    ((hi s (by linarith)).add (hw.abs.const_mul (Real.exp (-s*(2*r^2)))))
    (local_estimate hr hs hp)
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul,integral_add (hi s (by linarith))
    (hw.abs.const_mul _),integral_const_mul] at hle
  unfold J at hc ht
  linarith

lemma heat_contradiction (hD : 0 < D) (hi : ∀ s > 0, Integrable (warm F s))
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ F t ∧ (0 < t → 0 < F t))
    (he : ∃ᶠ s : ℝ in atTop, |∫ t, warm F s t| ≤ C*Real.exp (-s*D)) : False := by
  obtain ⟨s,hs,hv⟩ := (he.and_eventually (heat_witness hD hi h C)).exists
  exact hv.not_ge ((le_abs_self _).trans hs)

end MMSE
