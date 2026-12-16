import MSpectrum
import MBernstein
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Power tests for the Gaussian spectrum -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

def node (hh : 0 < h) (a t : ℝ) : I :=
  ⟨Real.exp (-h*level a t), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (level_nonneg a t))⟩

lemma node_cont (hh : 0 < h) (a : ℝ) : Continuous (node hh a) :=
  (Real.continuous_exp.comp (continuous_const.mul (level_cont a))).subtype_mk _

def readout (hh : 0 < h) (a r s : ℝ) (g : Test) :=
  ∫ t, spec a r s t*g (node hh a t)

def normCap (s : ℝ) := ∫ t, heat s t*kappa 0

lemma normCap_nonneg (s : ℝ) : 0 ≤ normCap s :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le kappa_pos.le

lemma readout_int (hs : 0 < s) (hh : 0 < h) (a r : ℝ) (g : Test) :
    Integrable (fun t => spec a r s t*g (node hh a t)) :=
  (spec_int hs a r).mul_bdd (g:=g ∘ node hh a)
    (g.continuous.comp (node_cont hh a)).aestronglyMeasurable
    (ae_of_all _ fun _ => g.norm_coe_le_norm _)

lemma cap_bound (hs : 0 < s) (a r : ℝ) : (∫ t, |spec a r s t|) ≤ normCap s :=
  integral_mono (spec_int hs _ _).abs ((heat_int hs).mul_const _) (spec_bound hs a r)

lemma readout_bound (hs : 0 < s) (hh : 0 < h) (a r : ℝ) (g : Test) :
    ‖readout hh a r s g‖ ≤ normCap s*‖g‖ := by
  rw [readout,Real.norm_eq_abs]
  apply abs_integral_le_integral_abs.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap_bound hs a r) (norm_nonneg g))
  rw [←integral_mul_const]
  apply integral_mono (readout_int hs hh a r g).abs ((spec_int hs _ _).abs.mul_const _)
  intro t
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left (by rw [←Real.norm_eq_abs]; exact g.norm_coe_le_norm _)
    (abs_nonneg _)

lemma readout_pow (hh : 0 < h) (a r s : ℝ) (n : ℕ) :
    readout hh a r s (coord^n) = transform a r (s+h*n) := by
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change spec a r s t * (coord^n) (node hh a t) = spec a r (s+h*n) t
  rw [ContinuousMap.pow_apply]
  change spec a r s t * Real.exp (-h*level a t)^n = _
  rw [spec,spec,mul_right_comm,←Real.exp_nat_mul,←Real.exp_add]
  congr 2
  ring

structure Mixture (ι : Type*) where
  a : ι → ℝ
  w : ι → ℝ
  r : ι → ℝ
  a_pos : ∀ i, 0 < a i
  w_pos : ∀ i, 0 < w i
  summable : Summable w

namespace Mixture
variable (P : Mixture ι)
def value (s : ℝ) := ∑' i, P.w i*transform (P.a i) (P.r i) s

lemma weighted {f : ι → ℝ} {b : ℝ} (hf : ∀ i, ‖f i‖ ≤ b) :
    Summable fun i => P.w i*f i := by
  apply (P.summable.mul_right b).of_norm_bounded
  intro i
  rw [norm_mul,Real.norm_eq_abs (P.w i),abs_of_pos (P.w_pos i)]
  exact mul_le_mul_of_nonneg_left (hf i) (P.w_pos i).le

lemma sum_readout (hs : 0 < s) (hh : 0 < h) (g : Test) :
    Summable fun i => P.w i*readout hh (P.a i) (P.r i) s g :=
  P.weighted fun _ => readout_bound hs hh _ _ g

lemma sum_value (hs : 0 < s) :
    Summable fun i => P.w i*transform (P.a i) (P.r i) s :=
  P.weighted (b:=normCap s) fun i => (show ‖_‖ ≤ _ by
    rw [transform,Real.norm_eq_abs]
    exact abs_integral_le_integral_abs.trans (cap_bound hs _ _))

end Mixture


end MMSE
