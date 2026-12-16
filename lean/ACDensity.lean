import ACRemainder

/-! # The local Gaussian mass through eighth order -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


open Low

def insideDensity (r s : ℝ) := (Low.band r s).indicator density

lemma density_integrable : Integrable density := by
  by_contra h
  exact one_ne_zero (density_mass.symm.trans (integral_undef h))

lemma inside_density_integrable (r s : ℝ) : Integrable (insideDensity r s) :=
  density_integrable.indicator (Low.band_meas _ _)

lemma moment_integrable : Integrable (fun y : ℝ => (y^2)^9 * density y) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
    (s:=((18:ℕ):ℝ)) (by norm_num)
  simp only [Real.rpow_natCast] at h
  refine (h.const_mul (√(2*π))⁻¹).congr (ae_of_all _ fun y => ?_)
  dsimp only [density]
  rw [show -(1/2:ℝ) * y^2 = -y^2/2 by ring]
  ring

variable {r s : ℝ}

lemma inside_density_bounds (hs : 0 < s) (hr : 0 < r) (y : ℝ) :
    0 ≤ density y - insideDensity r s y ∧
    density y - insideDensity r s y ≤ s^9/(r^2)^9*((y^2)^9 * density y) := by
  have hd := density_pos y
  rw [insideDensity]
  by_cases h : y ∈ Low.band r s
  · rw [indicator_of_mem h,sub_self]
    exact ⟨le_refl _,by positivity⟩
  rw [indicator_of_notMem h,sub_zero,← mul_assoc]
  refine ⟨hd.le,le_mul_of_one_le_left hd.le ?_⟩
  have hv : r ≤ |√s*y| := le_of_not_gt fun h' => h (abs_le.mp h'.le)
  have hh := pow_le_pow_left₀ hr.le hv 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hs.le] at hh
  rw [div_mul_eq_mul_div,← mul_pow,one_le_div (by positivity)]
  exact pow_le_pow_left₀ (sq_nonneg _) hh _

lemma density_tail (hr : 0 < r) :
    Tendsto (fun s => (1 - ∫ y, insideDensity r s y)/s^8) (𝓝[>] 0) (𝓝 0) := by
  let M := ∫ y : ℝ, (y^2)^9 * density y
  have ht : Tendsto (fun s : ℝ => s/(r^2)^9 * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).div_const ((r^2)^9)).mul_const M)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [← density_mass,← integral_sub density_integrable (inside_density_integrable _ _)]
    exact div_nonneg (integral_nonneg (fun y => (inside_density_bounds hs' hr y).1))
      (by positivity)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have h := integral_mono (density_integrable.sub (inside_density_integrable r s))
    (moment_integrable.const_mul (s^9/(r^2)^9)) (fun y => (inside_density_bounds hs' hr y).2)
  simp only [Pi.sub_apply] at h
  rw [integral_sub density_integrable (inside_density_integrable _ _),density_mass,
    integral_const_mul] at h
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  unfold M
  field_simp


end Three

end MMSE
