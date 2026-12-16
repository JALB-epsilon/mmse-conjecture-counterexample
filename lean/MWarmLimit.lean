import MPeano

/-! # Gaussian rescaling of the first unmatched derivative -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b c d δ s t r x y z h T C : ℝ} {m n k j : ℕ} {f g : ℝ → ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


lemma warm_rescale (hg : ∀ x, f x = x^n*g x) (hs : 0 < s) :
    (∫ u : ℝ, u^n*heat 1 u*g (u/√s)) =
      (√s)^(n+1)*∫ t, warm f s t := by
  have hp := Real.sqrt_pos_of_pos hs
  have ht := Measure.integral_comp_div (warm f s) (√s)
  rw [abs_of_pos hp,smul_eq_mul] at ht
  rw [pow_succ,mul_assoc,←ht,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have he : heat s (u/√s) = heat 1 u := by
    rw [heat,heat,div_pow,Real.sq_sqrt hs.le]
    congr 1
    field_simp
  rw [warm,he,hg,div_pow]
  field_simp

theorem QuotientAt.gaussian (h : QuotientAt f n c) :
    Tendsto (fun s : ℝ => (√s)^(n+1)*∫ t, warm f s t) atTop (𝓝 (kernelMoment n*c)) := by
  obtain ⟨g,hg,ht,⟨B,hB,hb⟩,he⟩ := h
  let F (s u : ℝ) := u^n*heat 1 u*g (u/√s)
  let v (u : ℝ) := u^n*heat 1 u
  have hi : Integrable v := kernel_int n
  have hm : ∀ᶠ s : ℝ in atTop, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s => hi.aestronglyMeasurable.mul
      (hg.comp (measurable_id.div_const (√s))).aestronglyMeasurable
  have hu : ∀ᶠ s : ℝ in atTop, ∀ᵐ u : ℝ, ‖F s u‖ ≤ |v u| * B := by
    filter_upwards with s
    filter_upwards with u
    change ‖v u*g (u/√s)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  have hl : ∀ᵐ u : ℝ, Tendsto (fun s : ℝ => F s u) atTop (𝓝 (v u*c)) :=
    ae_of_all _ fun u => (ht.comp (Real.tendsto_sqrt_atTop.const_div_atTop u)).const_mul _
  have hd := tendsto_integral_filter_of_dominated_convergence _ hm hu (hi.abs.mul_const B) hl
  rw [integral_mul_const] at hd
  exact hd.congr' ((eventually_gt_atTop 0).mono fun _ hs => warm_rescale he hs)

def resolutionFactor (j : ℕ) (a s : ℝ) := s^j*√s*Real.exp (s*rate a)

lemma resolutionFactor_pos (j : ℕ) (a : ℝ) (hs : 0 < s) : 0 < resolutionFactor j a s := by
  unfold resolutionFactor
  positivity

lemma resolutionFactor_small (j : ℕ) (hT : rate a < T) :
    Tendsto (fun s => resolutionFactor j a s*Real.exp (-s*T)) atTop (𝓝 0) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((j:ℝ)+1/2) _ (sub_pos.mpr hT)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [resolutionFactor,Real.rpow_add hs,Real.rpow_natCast,← Real.sqrt_eq_rpow,mul_assoc (s^j*√s),
    ←Real.exp_add]
  ring_nf

lemma warm_even (hf : QuotientAt f (2*j) (c/(2*j).factorial)) (a : ℝ) :
    Tendsto (fun s : ℝ => resolutionFactor j a s*
      (Real.exp (-s*rate a)*∫ t, warm (weightedWave a f) s t))
      atTop (𝓝 (√(π/2)*c/(2^j*j.factorial))) := by
  have ht := (hf.kernel a).gaussian
  have hc : kernelMoment (2*j)*(c/(2*j).factorial/2) = √(π/2)*c/(2^j*j.factorial) := by
    rw [kernel_even,show (2:ℝ)*π = 2^2*(π/2) by ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    field_simp
  rw [hc] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [resolutionFactor,pow_succ,pow_mul,Real.sq_sqrt hs.le,neg_mul,Real.exp_neg]
  field_simp


end MMSE
