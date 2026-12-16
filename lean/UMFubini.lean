import UMKernel

/-! # Fubini on the original Mellin contour -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {N x t B A : ℝ} {ζ : ℂ}

lemma exp_abs_integrable {c : ℝ} (hc : c < 0) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) := by
  apply integrableOn_univ.mp
  rw [← Iic_union_Ioi (a:=0)]
  apply IntegrableOn.union
  · apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    refine ((integrableOn_congr_fun (g:=fun x => Real.exp (c * -x))
      (fun x hx => by rw [abs_of_neg (show x < 0 from hx)]) measurableSet_Iio).mpr ?_)
    exact (integrableOn_exp_mul_Ioi hc (-(0:ℝ))).comp_neg_Iio
  · exact (integrableOn_congr_fun (fun x hx => by rw [abs_of_pos (show 0 < x from hx)])
      measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi hc 0)

lemma kernel_cont {E : Type*} [TopologicalSpace E] {s : E → ℂ} {z : E → ℝ} {u : E}
    (hs : ContinuousAt s u) (hz : ContinuousAt z u)
    (hp : 0 < (s u).re) (hd : den (level N (z u)) (s u) ≠ 0) (ζ : ℂ) :
    ContinuousAt (fun v => kernel N ζ (z v) (s v)) u := by
  have h0 : s u ≠ 0 := by intro h; rw [h,Complex.zero_re] at hp; exact hp.false
  have h₁ := hs.cpow (continuousAt_const (y:=expo ζ)) (Complex.mem_slitPlane_iff.mpr (.inl hp))
  have hc : Continuous Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext fun _ =>
      Real.tanh_eq_sinh_div_cosh _]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  have hh : Continuous (level N) := continuous_const.add
    (Real.continuous_cosh.log (fun x => (Real.cosh_pos x).ne'))
  have h₂ := Complex.continuous_ofReal.continuousAt.comp hz
  have h₃ := Complex.continuous_ofReal.continuousAt.comp (hc.continuousAt.comp hz)
  have h₄ := Complex.continuous_ofReal.continuousAt.comp (hh.continuousAt.comp hz)
  refine ContinuousAt.div ?_ ?_ hd
  · exact (h₁.mul (((h₂.pow 2).neg.div (continuousAt_const.mul hs)
      (mul_ne_zero (by norm_num) h0)).cexp)).mul (h₃.pow 2)
  · exact continuousAt_const.add (((hs.div_const _).sub h₄).cexp)

private lemma prod_int {S : Set ℝ} (hS : MeasurableSet S)
    (s : ℝ → ℂ) (hs : Continuous s)
    (hp : ∀ u ∈ S, 0 < (s u).re)
    (hd : ∀ u ∈ S, ∀ z : ℝ, den (level N z) (s u) ≠ 0)
    {f g : ℝ → ℝ} (hf : IntegrableOn f S) (hg : Integrable g)
    (h : ∀ u ∈ S, ∀ z : ℝ, ‖kernel N ζ z (s u)‖ ≤ f u * g z) :
    Integrable (Function.uncurry (fun u z => kernel N ζ z (s u)))
      ((volume.restrict S).prod volume) := by
  have hc : ContinuousOn (Function.uncurry (fun u z => kernel N ζ z (s u))) (S ×ˢ univ) :=
    fun p hp' => (kernel_cont (s:=fun p : ℝ × ℝ => s p.1) (z:=Prod.snd)
      (hs.comp continuous_fst).continuousAt continuous_snd.continuousAt
      (hp _ hp'.1) (hd _ hp'.1 _) ζ).continuousWithinAt
  have hmeas : MeasurableSet (S ×ˢ (univ : Set ℝ)) := hS.prod MeasurableSet.univ
  have hprod : (volume.restrict S).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (S ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  apply (Integrable.mul_prod hf hg).mono'
  · rw [hprod]; exact hc.aestronglyMeasurable hmeas
  · rw [hprod]
    exact (ae_restrict_mem hmeas).mono fun p hp' => h p.1 hp'.1 p.2

lemma real_prod_int (hN : 10000 ≤ N) (ζ : ℂ) :
    Integrable (Function.uncurry (fun x : ℝ => fun z => kernel N ζ z x))
      ((volume.restrict (Ioi (start N))).prod volume) := by
  refine prod_int measurableSet_Ioi _ Complex.continuous_ofReal ?_
    (fun x _ z => real_den_ne _ x)
    (Integrable.const_mul (integrableOn_exp_mul_Ioi (by norm_num : -(1/100:ℝ) < 0) _)
      (Real.exp (overhead N ζ))) (exp_abs_integrable (by norm_num : -(1/100:ℝ) < 0))
    (fun x hx z => real_bound hN (le_of_lt hx) ζ z)
  intro x hx
  rw [Complex.ofReal_re]
  exact lt_trans (by linarith [start_large hN] : 0 < start N) hx

lemma vertical_prod_int (hN : 10000 ≤ N) (ζ : ℂ) :
    Integrable (Function.uncurry (fun t z => kernel N ζ z (line (start N) t)))
      ((volume.restrict (Ioc (-height) 0)).prod volume) := by
  have hp : 0 < start N := by linarith [start_large hN]
  exact prod_int measurableSet_Ioc _ (by unfold line; fun_prop)
    (fun t _ => by rw [line_re]; exact hp) (fun t _ z => vertical_den_ne hN t z)
    (integrableOn_const (C:=2 * Real.exp (overhead N ζ)) (by rw [Real.volume_Ioc]; finiteness))
    (integrable_exp_neg_mul_sq (by positivity : 0 < 49/100/start N))
    (fun _ ht z => vertical_bound hN (Ioc_subset_Icc_self ht) ζ z)

/-- Absolute convergence on the vertical connector. -/
theorem vertical_integrable (hN : 10000 ≤ N) (ζ : ℂ) :
    IntervalIntegrable (fun t : ℝ => (line (start N) t)^(-1-I*ζ) *
      logistic N (line (start N) t)) volume (-height) 0 := by
  have hp : 0 < start N := by linarith [start_large hN]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr height_pos.le)).mpr
  exact (vertical_prod_int hN ζ).integral_prod_left.congr (ae_of_all _
    fun t => (kernel_integral N ζ (line_nz hp t)).symm)

/-- Absolute convergence on the positive ray. -/
theorem ray_integrable (hN : 10000 ≤ N) (ζ : ℂ) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-1-I*ζ) * logistic N x) (Ioi (start N)) := by
  refine (real_prod_int hN ζ).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := lt_trans (by linarith [start_large hN] : 0 < start N) hx
  exact (kernel_integral N ζ (Complex.ofReal_ne_zero.mpr hp.ne')).symm

def up (F : ℂ → ℂ) (x h : ℝ) : ℂ := I * ∫ t in (-h)..0, F (line x t)

def upper (F : ℂ → ℂ) (a h : ℝ) : ℂ := up F a h + ∫ x : ℝ in Ioi a, F x

lemma tail_fubini (hN : 10000 ≤ N) (ζ : ℂ) :
    Integrable (fun z => upper (kernel N ζ z) (start N) height) ∧
    tail N ζ (logistic N) = ∫ z, upper (kernel N ζ z) (start N) height := by
  have hp : 0 < start N := by linarith [start_large hN]
  have hv := vertical_prod_int hN ζ
  have hr := real_prod_int hN ζ
  have hi : Integrable (fun z => up (kernel N ζ z) (start N) height) := by
    simp only [up,intervalIntegral.integral_of_le (neg_nonpos.mpr height_pos.le)]
    exact hv.integral_prod_right.const_mul I
  have hi' : Integrable (fun z => ∫ x : ℝ in Ioi (start N), kernel N ζ z x) :=
    hr.integral_prod_right
  refine ⟨hi.add hi',?_⟩
  change (∫ t in (-height)..0, I * ((line (start N) t)^(-1-I*ζ) *
    logistic N (line (start N) t))) +
    (∫ x : ℝ in Ioi (start N), (x:ℂ)^(-1-I*ζ) * logistic N x) = _
  unfold upper
  rw [integral_add hi hi']
  congr 1
  · simp only [up,intervalIntegral.integral_of_le (neg_nonpos.mpr height_pos.le)]
    erw [integral_const_mul,integral_const_mul]
    exact congrArg (I * ·) ((integral_congr_ae (ae_of_all _ fun t =>
      kernel_integral N ζ (line_nz hp t))).trans (integral_integral_swap hv))
  · rw [← integral_integral_swap hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    exact kernel_integral N ζ (Complex.ofReal_ne_zero.mpr (hp.trans hx).ne')

end MMSE.Inverse.Mellin
