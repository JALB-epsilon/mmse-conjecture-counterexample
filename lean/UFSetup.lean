import UDSetup
import Mathlib.Analysis.Fourier.Inversion

/-! # Weighted Fourier bounds on logarithmic profiles -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

/-- Fourier transform in the log-SNR coordinate, at angular frequency ω. -/
def spec (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * ω * x) * (f x : ℂ)

def cost (ω : ℝ) := Real.exp (2 * √(π * |ω|))

structure Small (f : ℝ → ℝ) (b : ℝ) : Prop where
  cont : Continuous f
  int : Integrable f
  bound : ∀ ω, cost ω * ‖spec f ω‖ ≤ b

variable {f g : ℝ → ℝ} {a b c x y A θ ω : ℝ}

lemma cost_pos (ω : ℝ) : 0 < cost ω := Real.exp_pos _

lemma spec_int (hf : Integrable f) (ω : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (-Complex.I * ω * x) * (f x : ℂ)) := by
  apply Integrable.mono' hf.norm
  · exact (show Continuous (fun x : ℝ => Complex.exp (-Complex.I * ω * x)) by
      fun_prop).aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable
  filter_upwards with x
  simp [Complex.norm_exp,Real.norm_eq_abs]

lemma spec_add (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    spec (f+g) ω = spec f ω + spec g ω := by
  simp only [spec,Pi.add_apply,Complex.ofReal_add,mul_add]
  exact integral_add (spec_int hf ω) (spec_int hg ω)

theorem Small.add (hf : Small f a) (hg : Small g b) : Small (f+g) (a+b) := by
  refine ⟨hf.cont.add hg.cont,hf.int.add hg.int,fun ω => ?_⟩
  rw [spec_add hf.int hg.int]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (cost_pos ω).le).trans ?_
  rw [mul_add]
  exact add_le_add (hf.bound ω) (hg.bound ω)

theorem Small.mono (hf : Small f a) (h : a ≤ b) : Small f b :=
  ⟨hf.cont, hf.int,fun ω => (hf.bound ω).trans h⟩

end Inverse

end MMSE
