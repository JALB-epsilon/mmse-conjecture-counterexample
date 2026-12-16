import UJDecay

/-! # Shifting the unbounded part of the residue integral -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N B r t : ℝ} {ζ : ℂ}

lemma Window.far_line (h : Window B N ζ) (hr : span ≤ r) (ht : t ∈ Icc (-span) 0) :
    Far N (line r t) := ⟨h.large,by rwa [line_re],by rwa [line_im]⟩

lemma Window.res_cont (h : Window B N ζ) : Continuous (fun r : ℝ => res N ζ r) := by
  rw [continuous_iff_continuousAt]
  intro r
  have hp : 0 < (pole N r).re := by
    rw [pole_real,point,line_re]
    linarith [h.pos,level_ge N r]
  exact (res_diff (step_real_pos r) hp ζ).continuousAt.comp
    Complex.continuous_ofReal.continuousAt

lemma Window.res_top (h : Window B N ζ) :
    IntegrableOn (fun r : ℝ => res N ζ r) (Ioi span) := by
  refine (ray_int span_pos.le (by norm_num : -(1/100:ℝ) < 0)
    (rayCost_pos B).le h.res_cont.continuousOn ?_).1
  intro r hr
  have hf := h.far_line hr ⟨neg_nonpos.mpr span_pos.le,le_rfl⟩
  simpa only [line_zero,Complex.ofReal_re] using h.far_bound hf

lemma Window.res_bottom (h : Window B N ζ) :
    IntegrableOn (fun r : ℝ => res N ζ (line r (-span))) (Ioi span) ∧
    ‖lowerRay (res N ζ) span span‖ ≤ 100 * rayCost B * Real.exp (-(11/10)*N) := by
  have hc : ContinuousOn (fun r => res N ζ (line r (-span))) (Ioi span) := by
    intro r hr
    have hf := h.far_line (le_of_lt hr) ⟨le_rfl,neg_nonpos.mpr span_pos.le⟩
    exact (((hf.diff ζ).continuousAt).comp (f:=fun x => line x (-span))
      (by unfold line; fun_prop)).continuousWithinAt
  have hi := ray_int span_pos.le (by norm_num : -(1/100:ℝ) < 0)
    (mul_nonneg (rayCost_pos B).le (Real.exp_nonneg (-(11/10)*N))) hc
    (fun r hr => h.deep_bound hr)
  exact ⟨hi.1,hi.2.trans_eq (by ring)⟩

lemma Window.res_shift (h : Window B N ζ) :
    upper (res N ζ) span span = lowerRay (res N ζ) span span := by
  have hc : Tendsto (fun x => up (res N ζ) x span) atTop (𝓝 0) := by
    apply up_tends_zero (C:=rayCost B) span_pos.le (by norm_num : -(1/100:ℝ) < 0)
    filter_upwards [eventually_ge_atTop span] with x hx t ht
    exact (h.far_bound (h.far_line hx ht)).trans_eq (by rw [line_re])
  have hl : ∀ᶠ b in atTop, loop (res N ζ) span b span = 0 := by
    filter_upwards [eventually_ge_atTop span] with b hb
    refine loop_zero hb span_pos.le fun z hz => ?_
    exact ((show Far N z from ⟨h.large,hz.1.1,hz.2⟩).diff ζ).differentiableWithinAt
  simpa only [add_zero] using shift h.res_top h.res_bottom.1 hc hl

lemma Window.rawRes_int (h : Window B N ζ) : Integrable (rawRes N ζ) := by
  have hr : IntegrableOn (rawRes N ζ) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi span_pos.le,show rawRes N ζ = fun r : ℝ => res N ζ r
      from funext fun _ => (res_real _ _ _).symm]
    exact (h.res_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union h.res_top
  apply integrableOn_univ.mp
  rw [← Iic_union_Ioi (a:=0)]
  apply IntegrableOn.union _ hr
  apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
  have hr' : IntegrableOn (rawRes N ζ) (Ioi (-0)) := by rwa [neg_zero]
  exact hr'.comp_neg_Iio.congr (ae_of_all _ (rawRes_even N ζ))

lemma Window.rawRes_split (h : Window B N ζ) :
    (∫ z, rawRes N ζ z) =
      2 * ((∫ r in (0:ℝ)..span, res N ζ r) + ∫ r : ℝ in Ioi span, res N ζ r) := by
  rw [← integral_add_compl measurableSet_Iic h.rawRes_int,compl_Iic]
  have he : (∫ z in Iic 0, rawRes N ζ z) = ∫ z in Ioi 0, rawRes N ζ z := by
    simpa only [neg_zero,rawRes_even] using (integral_comp_neg_Iic 0 (rawRes N ζ))
  rw [he,← two_mul,← Ioc_union_Ioi_eq_Ioi span_pos.le,
    show rawRes N ζ = fun r : ℝ => res N ζ r from funext fun _ => (res_real _ _ _).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h.res_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) h.res_top,
    intervalIntegral.integral_of_le span_pos.le]

end MMSE.Inverse.Mellin
