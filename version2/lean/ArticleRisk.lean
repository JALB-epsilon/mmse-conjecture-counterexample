import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.Sub

/-! # Lemma 2.1: elementary properties of the risk of a finite positive measure -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Real Topology

namespace Article

/-- The Gaussian kernel. -/
def ker (s y u : ℝ) : ℝ := Real.exp (-(s * (y - u) ^ 2 / 2))

/-- The conditional mean `m_P(s,y)`. -/
def mean (P : Measure ℝ) (s y : ℝ) : ℝ := (∫ u, u * ker s y u ∂P) / ∫ u, ker s y u ∂P

/-- The local risk `R_P(s,y)`. -/
def risk (P : Measure ℝ) (s y : ℝ) : ℝ := ∫ u, (u - mean P s y) ^ 2 * ker s y u ∂P

/-- The risk `B_P(s)`. -/
def B (P : Measure ℝ) (s : ℝ) : ℝ := s * √s / √(2 * π) * ∫ y, risk P s y

variable {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] {s y a : ℝ}

lemma ker_pos (s y u : ℝ) : 0 < ker s y u := Real.exp_pos _

lemma ker_le (hs : 0 < s) (y u : ℝ) : ker s y u ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma ker_cont (s y : ℝ) : Continuous (ker s y) := by unfold ker; fun_prop

lemma sq_ker_le (hs : 0 < s) (y a u : ℝ) : (u - a) ^ 2 * ker s y u ≤ 4 / s + 2 * (y - a) ^ 2 := by
  have h1 : s * (y - u) ^ 2 / 2 * ker s y u ≤ 1 := by
    have h := Real.add_one_le_exp (s * (y - u) ^ 2 / 2)
    rw [ker, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have h2 : (y - u) ^ 2 * ker s y u ≤ 2 / s := by
    rw [le_div_iff₀ hs]
    linarith
  have h3 : (y - a) ^ 2 * ker s y u ≤ (y - a) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (ker_le hs y u)
  have h4 : (u - a) ^ 2 ≤ 2 * (y - u) ^ 2 + 2 * (y - a) ^ 2 := by nlinarith [sq_nonneg ((y-u)+(y-a))]
  calc (u - a) ^ 2 * ker s y u ≤ (2 * (y - u) ^ 2 + 2 * (y - a) ^ 2) * ker s y u :=
        mul_le_mul_of_nonneg_right h4 (ker_pos _ _ _).le
    _ = 2 * ((y - u) ^ 2 * ker s y u) + 2 * ((y - a) ^ 2 * ker s y u) := by ring
    _ ≤ 2 * (2 / s) + 2 * (y - a) ^ 2 := by linarith
    _ = 4 / s + 2 * (y - a) ^ 2 := by ring

lemma int_sq (P : Measure ℝ) [IsFiniteMeasure P] (hs : 0 < s) (y a : ℝ) :
    Integrable (fun u => (u - a) ^ 2 * ker s y u) P := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) (4 / s + 2 * (y - a) ^ 2)
    (ae_of_all _ fun u => ?_)
  · exact ((continuous_id.sub continuous_const).pow 2).mul (ker_cont s y)
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ker_pos _ _ _).le)]
    exact sq_ker_le hs y a u

lemma int_ker (P : Measure ℝ) [IsFiniteMeasure P] (hs : 0 < s) (y : ℝ) : Integrable (ker s y) P := by
  refine Integrable.of_bound (ker_cont s y).aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (ker_pos _ _ _).le]
  exact ker_le hs y u

lemma int_first (P : Measure ℝ) [IsFiniteMeasure P] (hs : 0 < s) (y : ℝ) :
    Integrable (fun u => u * ker s y u) P := by
  refine (((int_sq P hs y (-1)).sub (int_sq P hs y 1)).const_mul (1/4)).congr (ae_of_all _ fun u => ?_)
  simp only [Pi.sub_apply]
  ring

lemma expand (P : Measure ℝ) [IsFiniteMeasure P] (hs : 0 < s) (y a : ℝ) :
    ∫ u, (u - a) ^ 2 * ker s y u ∂P = (∫ u, (u - 0) ^ 2 * ker s y u ∂P)
      - 2 * a * (∫ u, u * ker s y u ∂P) + a ^ 2 * ∫ u, ker s y u ∂P := by
  have h1 : Integrable (fun u => (u - 0) ^ 2 * ker s y u - 2 * a * (u * ker s y u)) P :=
    (int_sq P hs y 0).sub ((int_first P hs y).const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (int_sq P hs y 0)
    ((int_first P hs y).const_mul _), ← integral_add h1 ((int_ker P hs y).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun u => by ring)

lemma mass_pos (hP : P ≠ 0) (hs : 0 < s) (y : ℝ) : 0 < ∫ u, ker s y u ∂P := by
  rw [integral_pos_iff_support_of_nonneg (fun u => (ker_pos s y u).le) (int_ker P hs y),
    Function.support_eq_univ fun u => (ker_pos s y u).ne']
  exact Measure.measure_univ_pos.mpr hP

/-- The conditional mean minimizes the quadratic loss. -/
theorem risk_min (P : Measure ℝ) [IsFiniteMeasure P] (hs : 0 < s) (y a : ℝ) :
    risk P s y ≤ ∫ u, (u - a) ^ 2 * ker s y u ∂P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp [risk]
  have h0 := mass_pos hP hs y
  have h1 : mean P s y * (∫ u, ker s y u ∂P) = ∫ u, u * ker s y u ∂P := div_mul_cancel₀ _ h0.ne'
  rw [risk, expand P hs y (mean P s y), expand P hs y a, ← h1]
  nlinarith [mul_nonneg h0.le (sq_nonneg (a - mean P s y))]

lemma risk_nonneg (P : Measure ℝ) (s y : ℝ) : 0 ≤ risk P s y :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (ker_pos _ _ _).le

/-- The local risk is superadditive. -/
theorem risk_superadditive (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q] (hs : 0 < s)
    (y : ℝ) : risk P s y + risk Q s y ≤ risk (P + Q) s y := by
  conv_rhs => rw [risk, integral_add_measure (int_sq P hs _ _) (int_sq Q hs _ _)]
  exact add_le_add (risk_min P hs y _) (risk_min Q hs y _)

theorem risk_mono (h : P ≤ Q) (hs : 0 < s) (y : ℝ) : risk P s y ≤ risk Q s y := by
  have e : P + (Q - P) = Q := by rw [add_comm]; exact Measure.sub_add_cancel_of_le h
  have h1 := risk_superadditive P (Q - P) hs y
  rw [e] at h1
  linarith [risk_nonneg (Q - P) s y]

/-- The loss of the estimator `y`. -/
def crude (P : Measure ℝ) (s y : ℝ) : ℝ := ∫ u, (u - y) ^ 2 * ker s y u ∂P

lemma second_moment (hs : 0 < s) :
    Integrable (fun z : ℝ => z ^ 2 * Real.exp (-(s * z ^ 2 / 2))) ∧
      s * √s / √(2 * π) * ∫ z : ℝ, z ^ 2 * Real.exp (-(s * z ^ 2 / 2)) = 1 := by
  constructor
  · refine (integrable_rpow_mul_exp_neg_mul_sq (half_pos hs) (by norm_num : (-1:ℝ) < 2)).congr
      (ae_of_all _ fun z => ?_)
    simp only [Real.rpow_two]
    congr 2
    ring
  · let v : NNReal := ⟨s⁻¹, (inv_pos.mpr hs).le⟩
    have hv : v ≠ 0 := by
      intro h
      exact (inv_pos.mpr hs).ne' (congrArg NNReal.toReal h)
    have h1 : ∫ z, z ^ 2 ∂gaussianReal 0 v = s⁻¹ := by
      have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
      simpa using h
    rw [integral_gaussianReal_eq_integral_smul hv] at h1
    have h2 (z : ℝ) : gaussianPDFReal 0 v z • z ^ 2 =
        √s / √(2 * π) * (z ^ 2 * Real.exp (-(s * z ^ 2 / 2))) := by
      have h3 : √(2 * π * (v:ℝ)) = √(2 * π) / √s := by
        change √(2 * π * s⁻¹) = _
        rw [← div_eq_mul_inv, Real.sqrt_div (by positivity)]
      have h4 : -(z - 0) ^ 2 / (2 * (v:ℝ)) = -(s * z ^ 2 / 2) := by
        change -(z - 0) ^ 2 / (2 * s⁻¹) = _
        field_simp
        ring
      rw [gaussianPDFReal, h3, h4, inv_div, smul_eq_mul]
      ring
    simp only [h2] at h1
    rw [integral_const_mul] at h1
    rw [mul_div_assoc, mul_assoc, h1, mul_inv_cancel₀ hs.ne']

lemma crude_int (P : Measure ℝ) [IsFiniteMeasure P] (hs : 0 < s) :
    Integrable (crude P s) ∧ s * √s / √(2 * π) * ∫ y, crude P s y = P.real univ := by
  let g : ℝ → ℝ := fun z => z ^ 2 * Real.exp (-(s * z ^ 2 / 2))
  obtain ⟨gi, gv⟩ := second_moment hs
  have gc : Continuous g := by fun_prop
  have e (y u : ℝ) : (u - y) ^ 2 * ker s y u = g (y - u) := by
    simp only [g, ker]
    rw [← neg_sub y u, neg_sq]
  have hF : Integrable (fun p : ℝ × ℝ => g (p.1 - p.2)) (volume.prod P) := by
    rw [integrable_prod_iff' (by fun_prop : Continuous fun p : ℝ × ℝ => g (p.1 - p.2)).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u => gi.comp_sub_right u, ?_⟩
    have h (u : ℝ) : ∫ y, ‖g (y - u)‖ = ∫ z, ‖g z‖ := integral_sub_right_eq_self (fun z => ‖g z‖) u
    simp only [h]
    exact integrable_const _
  have h1 : crude P s = fun y => ∫ u, g (y - u) ∂P := by
    funext y
    simp only [crude, e]
  constructor
  · rw [h1]
    exact hF.integral_prod_left
  · rw [h1, integral_integral_swap hF]
    have h (u : ℝ) : ∫ y, g (y - u) = ∫ z, g z := integral_sub_right_eq_self g u
    simp only [h, integral_const, smul_eq_mul]
    rw [mul_left_comm, gv, mul_one]

lemma joint_meas (P : Measure ℝ) [IsFiniteMeasure P] (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    Measurable fun y => ∫ u, f (y, u) ∂P :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma risk_meas (P : Measure ℝ) [IsFiniteMeasure P] (s : ℝ) : Measurable (risk P s) := by
  have k : Measurable fun p : ℝ × ℝ => ker s p.1 p.2 := by unfold ker; fun_prop
  have hm : Measurable (mean P s) :=
    (joint_meas P (fun p => p.2 * ker s p.1 p.2) (measurable_snd.mul k)).div (joint_meas P _ k)
  exact joint_meas P (fun p => (p.2 - mean P s p.1) ^ 2 * ker s p.1 p.2)
    (((measurable_snd.sub (hm.comp measurable_fst)).pow_const 2).mul k)

lemma risk_int (P : Measure ℝ) [IsFiniteMeasure P] (hs : 0 < s) : Integrable (risk P s) :=
  (crude_int P hs).1.mono' (risk_meas P s).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (risk_nonneg P s y)]
      exact risk_min P hs y y)

/-- Lemma 2.1(ii), the bounds. -/
theorem B_bounds (P : Measure ℝ) [IsFiniteMeasure P] (hs : 0 < s) : 0 ≤ B P s ∧ B P s ≤ P.real univ := by
  refine ⟨mul_nonneg (by positivity) (integral_nonneg (risk_nonneg P s)), ?_⟩
  rw [← (crude_int P hs).2]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (risk_int P hs) (crude_int P hs).1 fun y => risk_min P hs y y) (by positivity)

/-- Lemma 2.1(ii), monotonicity. -/
theorem B_mono (h : P ≤ Q) (hs : 0 < s) : B P s ≤ B Q s :=
  mul_le_mul_of_nonneg_left (integral_mono (risk_int P hs) (risk_int Q hs) (risk_mono h hs))
    (by positivity)

/-- Lemma 2.1(iii). An increasing sequence that converges to `P` satisfies the hypotheses. -/
theorem B_limit {p : ℕ → Measure ℝ} (h : ∀ k, p k ≤ P)
    (hm : Tendsto (fun k => (p k).real univ) atTop (𝓝 (P.real univ))) (hs : 0 < s) :
    Tendsto (fun k => B (p k) s) atTop (𝓝 (B P s)) := by
  have hf (k : ℕ) : IsFiniteMeasure (p k) := isFiniteMeasure_of_le P (h k)
  rcases eq_or_ne P 0 with rfl | hP
  · have h0 (k : ℕ) : p k = 0 := le_antisymm (h k) (Measure.zero_le _)
    simp [h0]
  have lim (f : ℝ → ℝ) (hc : Continuous f) (C : ℝ) (hC : ∀ u, |f u| ≤ C) :
      Tendsto (fun k => ∫ u, f u ∂p k) atTop (𝓝 (∫ u, f u ∂P)) := by
    have hi (M : Measure ℝ) [IsFiniteMeasure M] : Integrable f M :=
      Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ hC)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun k => C * (P.real univ - (p k).real univ)) atTop (𝓝 0) := by
      have h5 := ((tendsto_const_nhds (x := P.real univ)).sub hm).const_mul C
      rwa [sub_self, mul_zero] at h5
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h2
    have e : p k + (P - p k) = P := by rw [add_comm]; exact Measure.sub_add_cancel_of_le (h k)
    have h3 : ∫ u, f u ∂P = (∫ u, f u ∂p k) + ∫ u, f u ∂(P - p k) := by
      conv_lhs => rw [← e]
      exact integral_add_measure (hi _) (hi _)
    have h4 : P.real univ = (p k).real univ + (P - p k).real univ := by
      conv_lhs => rw [← e]
      exact measureReal_add_apply
    rw [h3, h4, sub_add_cancel_left, norm_neg, add_sub_cancel_left]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ hC)
  have point (y : ℝ) : Tendsto (fun k => risk (p k) s y) atTop (𝓝 (risk P s y)) := by
    have l0 := lim _ (ker_cont s y) 1 fun u => by
      rw [abs_of_pos (ker_pos s y u)]
      exact ker_le hs y u
    have lq (a : ℝ) := lim (fun u => (u - a) ^ 2 * ker s y u)
      (((continuous_id.sub continuous_const).pow 2).mul (ker_cont s y)) (4 / s + 2 * (y - a) ^ 2)
      fun u => by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (ker_pos _ _ _).le)]
        exact sq_ker_le hs y a u
    have l1 : Tendsto (fun k => ∫ u, u * ker s y u ∂p k) atTop (𝓝 (∫ u, u * ker s y u ∂P)) := by
      have e (M : Measure ℝ) [IsFiniteMeasure M] : ∫ u, u * ker s y u ∂M =
          1/4 * ((∫ u, (u - (-1)) ^ 2 * ker s y u ∂M) - ∫ u, (u - 1) ^ 2 * ker s y u ∂M) := by
        rw [← integral_sub (int_sq M hs y _) (int_sq M hs y _), ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun u => by ring)
      simp only [e]
      exact ((lq (-1)).sub (lq 1)).const_mul _
    have lm : Tendsto (fun k => mean (p k) s y) atTop (𝓝 (mean P s y)) :=
      l1.div l0 (mass_pos hP hs y).ne'
    have e (M : Measure ℝ) [IsFiniteMeasure M] : risk M s y = (∫ u, (u - 0) ^ 2 * ker s y u ∂M)
        - 2 * mean M s y * (∫ u, u * ker s y u ∂M) + mean M s y ^ 2 * ∫ u, ker s y u ∂M :=
      expand M hs y _
    rw [e P]
    refine Tendsto.congr (fun k => (e (p k)).symm) ?_
    exact ((lq 0).sub ((lm.const_mul 2).mul l1)).add ((lm.pow 2).mul l0)
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (crude P s)
    (fun k => (risk_meas (p k) s).aestronglyMeasurable) (crude_int P hs).1
    (fun k => ae_of_all _ fun y => ?_) (ae_of_all _ point))
  rw [Real.norm_of_nonneg (risk_nonneg _ s y)]
  exact (risk_mono (h k) hs y).trans (risk_min P hs y y)

/-- Lemma 2.1(i): the risk of a dilated and translated copy. -/
theorem B_copy (P : Measure ℝ) [IsFiniteMeasure P] {w : ℝ} (hw : 0 < w) (c v : ℝ) (hs : 0 < s) :
    B ((ENNReal.ofReal w • P).map fun u => c + Real.exp (-v/2) * u) s = w * B P (s * Real.exp (-v)) := by
  set q := Real.exp (-v/2) with hq
  have q0 : 0 < q := Real.exp_pos _
  have q2 : Real.exp (-v) = q ^ 2 := by
    rw [hq, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hT : MeasurableEmbedding fun u : ℝ => c + q * u :=
    ((Homeomorph.mulLeft₀ q q0.ne').trans (Homeomorph.addLeft c)).measurableEmbedding
  have hi (f : ℝ → ℝ) : ∫ u, f u ∂((ENNReal.ofReal w • P).map fun u => c + q * u) =
      w * ∫ u, f (c + q * u) ∂P := by
    rw [hT.integral_map, integral_smul_measure, ENNReal.toReal_ofReal hw.le, smul_eq_mul]
  have hk (z u : ℝ) : ker s (c + q * z) (c + q * u) = ker (s * q ^ 2) z u := by
    unfold ker
    congr 1
    ring
  have hm (h0 : P ≠ 0) (z : ℝ) : mean ((ENNReal.ofReal w • P).map fun u => c + q * u) s (c + q * z) =
      c + q * mean P (s * q ^ 2) z := by
    have hd := (mass_pos h0 (by positivity : 0 < s * q ^ 2) z).ne'
    rw [mean, hi, hi, mul_div_mul_left _ _ hw.ne']
    simp only [hk]
    have e : ∫ u, (c + q * u) * ker (s * q ^ 2) z u ∂P =
        c * (∫ u, ker (s * q ^ 2) z u ∂P) + q * ∫ u, u * ker (s * q ^ 2) z u ∂P := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((int_ker P (by positivity) z).const_mul _) ((int_first P (by positivity) z).const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun u => by ring)
    rw [e, mean]
    field_simp
  have hr (z : ℝ) : risk ((ENNReal.ofReal w • P).map fun u => c + q * u) s (c + q * z) =
      w * q ^ 2 * risk P (s * q ^ 2) z := by
    rcases eq_or_ne P 0 with h0 | h0
    · simp [risk, h0]
    rw [risk, hi, hm h0, risk, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by simp only [hk]; ring)
  have hy : ∫ y, risk ((ENNReal.ofReal w • P).map fun u => c + q * u) s y =
      q * ∫ z, risk ((ENNReal.ofReal w • P).map fun u => c + q * u) s (c + q * z) := by
    rw [Measure.integral_comp_mul_left (fun y => risk ((ENNReal.ofReal w • P).map
      fun u => c + q * u) s (c + y)) q, integral_add_left_eq_self, abs_of_pos (inv_pos.mpr q0),
      smul_eq_mul, mul_inv_cancel_left₀ q0.ne']
  rw [B, B, hy]
  simp only [hr]
  rw [integral_const_mul, q2, Real.sqrt_mul hs.le, Real.sqrt_sq q0.le]
  ring

#print axioms risk_superadditive
#print axioms B_bounds
#print axioms B_mono
#print axioms B_limit
#print axioms B_copy
end Article
