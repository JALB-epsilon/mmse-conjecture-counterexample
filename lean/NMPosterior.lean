import NMKernel

/-! # Gaussian likelihood and conditional moments in scaled observation coordinates -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Component
open Heat.Conditioning

variable {s : ℝ}

lemma phase_real (hs : 0 ≤ s) (b : ℝ≥0) (x z : ℝ) :
    phase b x s z = (((b:ℝ)/(2*stretch s b)*z^2 + x/stretch s b*z +
      (-Real.log (stretch s b)/2 - s*x^2/(2*stretch s b)) : ℝ) : ℂ) := by
  rw [phase,quad_real,linear_real,free_real b x hs]
  push_cast
  rfl

lemma part_real_pos (hs : 0 ≤ s) (b : ℝ≥0) (x z : ℝ) :
    0 < (part b x s z).re ∧ (part b x s z).im = 0 := by
  rw [part,phase_real hs,← Complex.ofReal_exp,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨Real.exp_pos _,rfl⟩

lemma likelihood_phase (hs : 0 ≤ s) (b : ℝ≥0) (x y : ℝ) :
    phase b x s (↑(√s*y:ℝ)) = ((-(y-√s*x)^2/(2*stretch s b)+y^2/2-
      Real.log (stretch s b)/2 : ℝ) : ℂ) := by
  rw [phase_real hs]
  congr 1
  have ha := stretch_pos hs b
  field_simp
  unfold stretch
  linear_combination (x^2 + (b:ℝ)*y^2) * Real.sq_sqrt hs

lemma part_scaled (hs : 0 ≤ s) (b : ℝ≥0) (x y : ℝ) :
    ((K (reduced s b) x (y/√(stretch s b)) / √(stretch s b) : ℝ) : ℂ) =
      (density y : ℂ) * part b x s (↑(√s*y:ℝ)) := by
  have ha := stretch_pos hs b
  have hu : y / √(stretch s b) - √(reduced s b)*x = (y-√s*x) / √(stretch s b) := by
    rw [reduced,Real.sqrt_div hs]; ring
  rw [K_eq,hu,div_pow,Real.sq_sqrt ha.le,part,likelihood_phase hs,← Complex.ofReal_exp,
    ← Complex.ofReal_mul,density]
  congr 1
  rw [mul_assoc,← Real.exp_add,← add_sub_assoc,Real.exp_sub,Real.exp_half (Real.log (stretch s b)),Real.exp_log ha]
  ring_nf

lemma mean_scaled (_hs : 0 ≤ s) (b : ℝ≥0) (x y : ℝ) :
    (((x-offset s b y 0)/stretch s b : ℝ):ℂ) =
      mean b x s (↑(√s*y:ℝ)) := by
  rw [mean,quad_real,linear_real,offset]
  push_cast
  ring

lemma variance_scaled (hs : 0 ≤ s) (b : ℝ≥0) :
    ((residualVar s b : ℝ):ℂ) = 2 * quad b s := by
  rw [residualVar_coe hs,quad_real]
  push_cast
  ring

lemma weighted (hs : 0 ≤ s) (b : ℝ≥0) (x y : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ((∫ u, K s u y * f u ∂gaussianReal x b : ℝ):ℂ) =
      (density y:ℂ) * part b x s (↑(√s*y:ℝ)) *
        ↑(∫ u, f u ∂gaussianReal ((x-offset s b y 0)/stretch s b) (residualVar s b)) := by
  have hm : Measurable (fun u => K s u y * f u) :=
    ((K_cont s).measurable.comp (measurable_id.prodMk measurable_const)).mul hf
  have he := conditional hs b x y 0 hf
  simp only [sub_zero] at he
  have hx : gaussianReal x b = (gaussianReal 0 b).map (fun u => x+u) := by
    rw [gaussianReal_map_const_add,zero_add]
  rw [hx,integral_map (by fun_prop) hm.aestronglyMeasurable,he,Complex.ofReal_mul,
    part_scaled hs]

lemma weighted_zero (hs : 0 ≤ s) (b : ℝ≥0) (x y : ℝ) :
    ((∫ u, K s u y ∂gaussianReal x b : ℝ):ℂ) =
      (density y:ℂ) * part b x s (↑(√s*y:ℝ)) := by
  simpa using weighted hs b x y (f:=fun _ => 1) measurable_const

lemma weighted_one (hs : 0 ≤ s) (b : ℝ≥0) (x y : ℝ) :
    ((∫ u, K s u y*u ∂gaussianReal x b : ℝ):ℂ) =
      (density y:ℂ) * part b x s (↑(√s*y:ℝ)) * mean b x s (↑(√s*y:ℝ)) := by
  rw [weighted hs b x y (f:=fun u => u) measurable_id',integral_id_gaussianReal,mean_scaled hs]

lemma weighted_two (hs : 0 ≤ s) (b : ℝ≥0) (x y : ℝ) :
    ((∫ u, K s u y*u^2 ∂gaussianReal x b : ℝ):ℂ) =
      (density y:ℂ) * part b x s (↑(√s*y:ℝ)) *
        (2 * quad b s + mean b x s (↑(√s*y:ℝ)) ^ 2) := by
  rw [weighted hs b x y (f:=fun u => u^2) (by fun_prop),second_gaussian,Complex.ofReal_add,
    Complex.ofReal_pow,mean_scaled hs,variance_scaled hs]

end MMSE.SamplingLaw.Component
