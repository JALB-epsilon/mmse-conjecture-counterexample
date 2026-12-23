import JournalRisk
import UContinuity

/-! # Lemma 2.1(iv), and the comparison of the risk with the MMSE -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Real Topology

namespace Journal

/-- The error `M_P = |P| M_{P/|P|}` of a finite positive measure. -/
def M (P : Measure ℝ) (s : ℝ) : ℝ := P.real univ * MMSE.mmse ((P univ)⁻¹ • P) s

variable {P : Measure ℝ} [IsFiniteMeasure P]

lemma normalized (hP : P ≠ 0) : IsProbabilityMeasure ((P univ)⁻¹ • P) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
    (Measure.measure_univ_ne_zero.mpr hP) (measure_ne_top P univ)]⟩

/-- Formula (2.2) for a probability measure. -/
theorem B_eq_mmse (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s) :
    B μ s = s * MMSE.mmse μ s := by
  have hq : 0 < √s := Real.sqrt_pos.mpr hs
  have hk (x y : ℝ) : MMSE.K s x (√s * y) = (√(2 * π))⁻¹ * ker s y x := by
    rw [MMSE.K_eq, ker, ← mul_sub, mul_pow, Real.sq_sqrt hs.le]
    congr 2
    ring
  have ha (y : ℝ) : MMSE.average μ s (√s * y) = mean μ s y := by
    simp only [MMSE.average, hk, mean, mul_assoc]
    rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (by positivity)]
    simp only [mul_comm]
  have hr (y : ℝ) : MMSE.risk μ s (√s * y) = (√(2 * π))⁻¹ * risk μ s y := by
    rw [MMSE.risk, MMSE.cost, ha, risk, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [hk]; ring)
  have h := Measure.integral_comp_mul_left (fun y => MMSE.risk μ s y) (√s)
  simp only [hr] at h
  rw [integral_const_mul, abs_of_pos (inv_pos.mpr hq), smul_eq_mul] at h
  have h2 : MMSE.mmse μ s = √s * ((√(2 * π))⁻¹ * ∫ y, risk μ s y) := by
    rw [h, mul_inv_cancel_left₀ hq.ne', MMSE.mmse]
  rw [B, h2]
  ring

lemma B_scale (c : ENNReal) (hc : c ≠ 0) (ht : c ≠ ⊤) (P : Measure ℝ) (s : ℝ) :
    B (c • P) s = c.toReal * B P s := by
  have h0 : c.toReal ≠ 0 := (ENNReal.toReal_pos hc ht).ne'
  have hm (y : ℝ) : mean (c • P) s y = mean P s y := by
    simp only [mean, integral_smul_measure, smul_eq_mul]
    exact mul_div_mul_left _ _ h0
  have hr (y : ℝ) : risk (c • P) s y = c.toReal * risk P s y := by
    simp only [risk, hm, integral_smul_measure, smul_eq_mul]
  simp only [B, hr, integral_const_mul]
  ring

/-- Formula (2.2): the risk is `s M_P(s)`. -/
theorem B_eq (hP : P ≠ 0) {s : ℝ} (hs : 0 < s) : B P s = s * M P s := by
  have := normalized hP
  have h0 := Measure.measure_univ_ne_zero.mpr hP
  have h1 := measure_ne_top P univ
  rw [M, mul_left_comm, ← B_eq_mmse _ hs, B_scale _ (ENNReal.inv_ne_zero.mpr h1)
    (ENNReal.inv_ne_top.mpr h0), ENNReal.toReal_inv, measureReal_def,
    mul_inv_cancel_left₀ (ENNReal.toReal_pos h0 h1).ne']

/-- Lemma 2.1(iv), continuity. -/
theorem M_continuous (hP : P ≠ 0) (hi : Integrable (fun x : ℝ => x ^ 2) P) : Continuous (M P) := by
  have := normalized hP
  exact continuous_const.mul (MMSE.Inverse.mmse_continuous
    (hi.smul_measure (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr hP))))

/-- Lemma 2.1(iv), the value at zero. -/
theorem M_zero (hP : P ≠ 0) (hi : Integrable (fun x : ℝ => x ^ 2) P) :
    M P 0 = P.real univ * Var[id; (P univ)⁻¹ • P] := by
  have := normalized hP
  rw [M]
  have hj : Integrable (fun x : ℝ => x ^ 2) ((P univ)⁻¹ • P) :=
    hi.smul_measure (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr hP))
  generalize (P univ)⁻¹ • P = μ at *
  have hk (x y : ℝ) : MMSE.K 0 x y = MMSE.K 0 0 y := by simp [MMSE.K_eq]
  have ha (y : ℝ) : MMSE.average μ 0 y = ∫ x, x ∂μ := by
    simp only [MMSE.average, hk]
    rw [integral_const_mul, integral_const, probReal_univ, one_smul,
      mul_div_cancel_left₀ _ (MMSE.K_pos 0 0 y).ne']
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [MMSE.mmse, MMSE.risk, MMSE.cost, ha, hk, integral_const_mul, integral_mul_const,
    MMSE.K_integral, one_mul, id]

#print axioms B_eq
#print axioms M_continuous
#print axioms M_zero
end Journal
