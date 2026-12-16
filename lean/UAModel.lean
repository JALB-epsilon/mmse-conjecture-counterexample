import UACompare
import UMBase

/-! # Exact profile for the three central sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

variable {k : ℕ} {P Q : Cloud} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}

namespace Mellin

/-- Integrand of the model with two equal ordinary weights and a central atom. -/
def logisticInside (N : ℝ) (s : ℂ) (z : ℝ) : ℂ :=
  Complex.exp (-(z:ℂ)^2 / (2*s)) * (Real.tanh z : ℂ)^2 / den (level N z) s

lemma logistic_eq (N : ℝ) (s : ℂ) :
    logistic N s = s ^ (1/2 : ℂ) * ∫ z : ℝ, logisticInside N s z := rfl

end Mellin

namespace Pattern

open Mellin

private lemma side_positive (t y : ℝ) :
    gk t y 1 = gk t y 0 * Real.exp (-t/2) * Real.exp (t*y) := by
  rw [gk, gk, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma side_negative (t y : ℝ) :
    gk t y (-1) = gk t y 0 * Real.exp (-t/2) * Real.exp (-(t*y)) := by
  rw [gk, gk, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

variable (p : Pattern k d)

def factor (t y : ℝ) := 2 * p.base.w 1 * gk t y 0 * Real.exp (-t/2)

private lemma factor_pos (t y : ℝ) : 0 < p.factor t y :=
  mul_pos (mul_pos (mul_pos (by norm_num) (p.base.pos _ p.pos))
    (gk_pos _ _ _)) (Real.exp_pos _)

lemma D_core (t y : ℝ) :
    p.core.D t y = ((p.factor t y * Real.cosh (t*y) : ℝ) : ℂ) := by
  rw [Cloud.D_real]
  congr 1
  rw [Cloud.Dpos, show p.core.S = {1,-1} from rfl, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1),
    p.core_weight (by simp [unitSites]), p.core_weight (by simp [unitSites]), p.pair,
    side_positive, side_negative, Real.cosh_eq, factor]
  ring

lemma N_core (t y : ℝ) :
    p.core.N t y = ((p.factor t y * Real.sinh (t*y) : ℝ) : ℂ) := by
  rw [Cloud.N, show p.core.S = {1,-1} from rfl, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1),
    p.core_weight (by simp [unitSites]), p.core_weight (by simp [unitSites]), p.pair,
    ek_real, ek_real, side_positive, side_negative, Real.sinh_eq, factor]
  push_cast
  ring

lemma m_core (t y : ℝ) : p.core.m t y = (Real.tanh (t*y) : ℂ) := by
  rw [Cloud.m, p.D_core, p.N_core, ← Complex.ofReal_div,
    mul_div_mul_left _ _ (p.factor_pos _ _).ne', Real.tanh_eq_sinh_div_cosh]


private lemma extra_ratio (N t y : ℝ) :
    tiny p.base N * gk t y 0 = p.factor t y * Real.cosh (t*y) *
      Real.exp (t/2 - Mellin.level N (t*y)) := by
  rw [tiny, factor, Mellin.level, Real.exp_sub, Real.exp_add, Real.exp_log (Real.cosh_pos _),
    neg_div, Real.exp_neg, Real.exp_neg]
  have hc := Real.cosh_pos (t*y)
  field_simp

lemma D_corePlus (N t y : ℝ) :
    (p.corePlus N).D t y = p.core.D t y * den (Mellin.level N (t*y)) t := by
  rw [corePlus, Cloud.D_addOrigin p.no_origin_core, ek_real, ← Complex.ofReal_mul,
    p.extra_ratio, p.D_core, den]
  push_cast
  ring

lemma m_corePlus (N t y : ℝ) :
    (p.corePlus N).m t y = (Real.tanh (t*y) : ℂ) / den (Mellin.level N (t*y)) t := by
  rw [← p.m_core, Cloud.m, p.D_corePlus, corePlus, Cloud.N_addOrigin p.no_origin_core,
    Cloud.m, div_div]

private lemma model_inside (N : ℝ) (ht : 0 < t) (y : ℝ) :
    ek t y 0 * p.core.m t y * (p.corePlus N).m t y = logisticInside N t (t*y) := by
  have he : ek t y 0 = Complex.exp (-((t*y : ℝ) : ℂ)^2 / (2*(t : ℂ))) := by
    rw [ek]
    congr 1
    push_cast
    have htc := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
    ring
  rw [he, p.m_core, p.m_corePlus, logisticInside]
  ring


/-- The exact inserted-atom response of the adjacent sites on the real axis. -/
lemma midGain_real (N : ℝ) (ht : 0 < t) :
    p.midGain N t = (tiny p.base N : ℂ) / (√(2*π) : ℝ) * logistic N t := by
  have hp : 0 < (t : ℂ).re := ht
  have h := p.block_real N t
  have he : (∫ y : ℝ, ek t y 0 * p.core.m t y * (p.corePlus N).m t y) =
      (t : ℂ)⁻¹ * ∫ z : ℝ, logisticInside N t z := by
    simp_rw [p.model_inside N ht]
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ht)]
    erw [Complex.real_smul, Complex.ofReal_inv]
  rw [midGain, corePlus, Cloud.B_addOrigin p.no_origin_core h.core h.middle hp]
  unfold corePlus at he
  rw [he, prefactor, logistic_eq]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

end Pattern

end Inverse

end MMSE
