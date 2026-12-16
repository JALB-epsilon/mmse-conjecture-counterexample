import MMinimum

/-! # An integrable bound for estimation errors outside a decoding interval -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def density (z : ℝ) := (√(2*π))⁻¹*Real.exp (-z^2/2)
def tail (d z : ℝ) := density z*(8*z^2+2*d^2)
def guard (d s : ℝ) (z : ℝ × ℝ) :=
  Real.exp (-s*(d^2/8)) *
    (tail d (z.2-√s*z.1-√s*d/2) + tail d (z.2-√s*z.1+√s*d/2))

lemma density_pos (z : ℝ) : 0 < density z := by unfold density; positivity
lemma density_even (z : ℝ) : density (-z) = density z := by simp [density]
lemma tail_nonneg (d z : ℝ) : 0 ≤ tail d z := by
  exact mul_nonneg (density_pos _).le (by positivity)
lemma tail_even (d z : ℝ) : tail d (-z) = tail d z := by simp [tail,density_even]
lemma guard_nonneg (d s : ℝ) (z : ℝ × ℝ) : 0 ≤ guard d s z :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg (tail_nonneg _ _) (tail_nonneg _ _))

lemma tail_cont (d : ℝ) : Continuous (tail d) := by unfold tail density;fun_prop

lemma tail_int (d : ℝ) : Integrable (tail d) := by
  have hh := integrable_rpow_mul_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)
    (show (-1:ℝ) < ↑(2:ℕ) by norm_num)
  simp only [Real.rpow_natCast] at hh
  have ht := integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)
  refine (((hh.const_mul 8).add (ht.const_mul (2*d^2))).const_mul (√(2*π))⁻¹).congr ?_
  filter_upwards with z
  simp only [tail,density,Pi.add_apply]
  ring_nf

lemma shifted (μ : Measure ℝ) [IsProbabilityMeasure μ] (hf : Integrable f)
    (hm : Measurable f) (s t : ℝ) :
    Integrable (fun z : ℝ × ℝ => f (z.2-√s*z.1+t)) (μ.prod volume) ∧
      (∫ z : ℝ × ℝ, f (z.2-√s*z.1+t) ∂μ.prod volume) = ∫ u, f u := by
  have hv (x y : ℝ) : y-√s*x+t = (t-√s*x)+y := by ring
  have hx (x : ℝ) : Integrable (fun y => f (y-√s*x+t)) := by
    simp only [hv]
    exact ((measurePreserving_add_left volume (t-√s*x)).integrable_comp
      hf.aestronglyMeasurable).mpr hf
  have h1 (g : ℝ → ℝ) (x : ℝ) : (∫ y, g (y-√s*x+t)) = ∫ y, g y := by
    simp only [hv,integral_add_left_eq_self]
  have hi : Integrable (fun z : ℝ × ℝ => f (z.2-√s*z.1+t)) (μ.prod volume) := by
    have hm' : Measurable (fun z : ℝ × ℝ => f (z.2-√s*z.1+t)) := by fun_prop
    rw [integrable_prod_iff hm'.aestronglyMeasurable]
    refine ⟨ae_of_all _ hx,?_⟩
    simp only [h1 (fun y => ‖f y‖)]
    exact integrable_const _
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [h1 f,integral_const,probReal_univ,one_smul]

def tailMass (d : ℝ) := (∫ z, tail d z)+(∫ z, tail d z)

lemma guard_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (d s : ℝ) :
    Integrable (guard d s) (μ.prod volume) ∧
    (∫ z, guard d s z ∂μ.prod volume) = tailMass d * Real.exp (-s*(d^2/8)) := by
  obtain ⟨i1,e1⟩ := shifted μ (tail_int d) (tail_cont d).measurable s (-(√s*d/2))
  obtain ⟨i2,e2⟩ := shifted μ (tail_int d) (tail_cont d).measurable s (√s*d/2)
  unfold guard
  simp only [sub_eq_add_neg] at *
  refine ⟨(i1.add i2).const_mul _,?_⟩
  rw [integral_const_mul,integral_add i1 i2,e1,e2,tailMass,mul_comm]


end MMSE
