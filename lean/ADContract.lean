import ADBase

/-! # Nonsingularity of the five contact equations from the strict contraction -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open Witness

variable {x u : Point}

lemma Contact.contract (h : Contact x)
    (hd : HasDerivAt (fun t : ℝ => step (x+t • u)) u 0) : u = 0 := by
  have hx : ∀ᶠ t : ℝ in 𝓝[≠] 0, x+t • u ∈ box := by
    have ht := (line_deriv x u).continuousAt
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (by simpa using h.interior)
  have hu : ‖u‖ ≤ 1/2 * ‖u‖ := by
    apply le_of_tendsto hd.tendsto_slope_zero.norm
    filter_upwards [self_mem_nhdsWithin,hx] with t ht hxt
    have hn : t ≠ 0 := ht
    simp only [zero_add,zero_smul,add_zero,norm_smul,norm_inv]
    refine (mul_le_mul_of_nonneg_left (step_lipschitz hxt h.mem) (by positivity)).trans_eq ?_
    rw [add_sub_cancel_left,norm_smul]
    field_simp
  exact norm_le_zero_iff.mp (by linarith only [hu])

def Stationary (f : ℝ → ℝ) := HasDerivAt f 0 0

namespace Stationary

variable {f g : ℝ → ℝ}

lemma add (hf : Stationary f) (hg : Stationary g) : Stationary (fun s => f s + g s) := by
  unfold Stationary at *
  simpa only [add_zero] using hf.add hg

lemma sub (hf : Stationary f) (hg : Stationary g) : Stationary (fun s => f s - g s) := by
  unfold Stationary at *
  simpa only [sub_zero] using hf.sub hg

lemma cmul (hf : Stationary f) (b : ℝ) : Stationary (fun s => b * f s) := by
  unfold Stationary at *
  simpa only [mul_zero] using hf.const_mul b

lemma zsmul (hf : Stationary f) (b : ℤ) : Stationary (fun s => b • f s) := by
  simpa only [zsmul_eq_mul] using hf.cmul b

lemma mix {f : ℝ → Fin 5 → ℝ} (hf : ∀ i, Stationary (fun s => f s i)) (j : Fin 5) :
    Stationary (fun s => Witness.mix (f s) j) :=
  (((((hf 0).zsmul (U j 0)).add ((hf 1).zsmul (U j 1))).add
    ((hf 2).zsmul (U j 2))).add ((hf 3).zsmul (U j 3))).add ((hf 4).zsmul (U j 4))

end Stationary

lemma Contact.raw_kernel (h : Contact x)
    (hd : ∀ n : ℕ, 3 ≤ n → n ≤ 7 → Stationary (fun t : ℝ => raw (base (x+t • u)) n)) :
    u = 0 := by
  refine h.contract (hasDerivAt_pi.mpr fun i => ?_)
  have hh (j : Fin 5) : Stationary (fun t : ℝ =>
      (Witness.multiplier j:ℤ) • Table.difference vars (j.val+3) (x+t • u)) := by
    simp only [raw_difference]
    exact ((hd (j.val+3) (by omega) (by omega)).cmul _).zsmul _
  have he : HasDerivAt (fun t : ℝ => correction vars i (x+t • u)) 0 0 := by
    simp only [apply_correction]
    exact Stationary.mix (f:=fun t j =>
      (Witness.multiplier j:ℤ) • Table.difference vars (j.val+3) (x+t • u)) hh i
  simpa only [zero_div,sub_zero] using
    (hasDerivAt_pi.mp (line_deriv x u) i).sub (he.div_const (Λ:ℝ))

end Design

end Three

end MMSE
