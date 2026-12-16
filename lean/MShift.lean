import MBase

/-! # Changing variables from additive noise to the observation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}

variable {f : ℝ → ℝ} {F : ℝ × ℝ → ℝ}

lemma shift_map (s x : ℝ) :
    noise.map (fun z => √s*x + z) = gaussianReal (√s*x) 1 := by
  simpa only [zero_add,noise] using gaussianReal_map_const_add (μ:=0) (v:=1) (√s*x)

lemma shift_integral (hf : Measurable f) (s x : ℝ) :
    (∫ z, f (√s*x + z) ∂noise) = ∫ y, K s x y*f y := by
  rw [←integral_map (show AEMeasurable (fun z : ℝ => √s*x + z) noise by fun_prop) hf.aestronglyMeasurable,
    shift_map,integral_gaussianReal_eq_integral_smul one_ne_zero]
  rfl

lemma shift_int (hf : Measurable f) (s x : ℝ) :
    Integrable (fun z => f (√s*x + z)) noise ↔ Integrable (fun y => K s x y*f y) := by
  rw [←Function.comp_def (f:=f) (g:=fun z : ℝ => √s*x + z),
    ←integrable_map_measure hf.aestronglyMeasurable (by fun_prop),shift_map,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF,smul_eq_mul,K]

def noisy (s : ℝ) (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := F (z.1, √s*z.1+z.2)
def weighted (s : ℝ) (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := K s z.1 z.2*F z

lemma noisy_meas (hf : Measurable F) (s : ℝ) : Measurable (noisy s F) :=
  hf.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => (z.1, √s*z.1+z.2)))

lemma weighted_meas (hf : Measurable F) (s : ℝ) : Measurable (weighted s F) :=
  (K_cont s).measurable.mul hf

omit [IsProbabilityMeasure μ] in
lemma weighting_iff (hf : Measurable F) (s : ℝ) :
    Integrable (noisy s F) (μ.prod noise) ↔ Integrable (weighted s F) (μ.prod volume) := by
  have hx (x : ℝ) : Measurable (fun y => F (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [integrable_prod_iff (noisy_meas hf _).aestronglyMeasurable,
    integrable_prod_iff (weighted_meas hf _).aestronglyMeasurable]
  refine and_congr (eventually_congr (ae_of_all _ fun x => shift_int (hx x) _ _)) ?_
  have he (x : ℝ) : (∫ z, ‖noisy s F (x,z)‖ ∂noise) = ∫ y, ‖weighted s F (x,y)‖ := by
    unfold noisy weighted
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (K_pos _ _ _)]
    exact shift_integral (hx x).abs s x
  simp only [he]

lemma weighting (hf : Measurable F) (hi : Integrable (noisy s F) (μ.prod noise)) :
    (∫ z, noisy s F z ∂μ.prod noise) = ∫ y, ∫ x, K s x y*F (x,y) ∂μ := by
  have hj := (weighting_iff hf s).mp hi
  change _ = ∫ y, ∫ x, weighted s F (x,y) ∂μ
  rw [←integral_prod_symm _ hj,integral_prod _ hj,integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x =>
    shift_integral (hf.comp (measurable_const.prodMk measurable_id)) s x)


end MMSE
