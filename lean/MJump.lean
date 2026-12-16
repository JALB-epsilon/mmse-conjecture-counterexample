import MPrimitive

/-! # Threshold limits uniform in the log ratio -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

def jump (a r s x t : ℝ) :=
  t⁻¹*(partialSpec a r s (x+t^2/2)-partialSpec a r s x)
def peak (s x : ℝ) := 2*(Real.exp (-s*x)*kappa 0)

lemma peak_pos (s x : ℝ) : 0 < peak s x :=
  mul_pos (by norm_num) (mul_pos (Real.exp_pos _) kappa_pos)

lemma jump_bound (hs : 0 < s) (ht : 0 < t) (a r x : ℝ) :
    ‖jump a r s x t‖ ≤ 2*kappa 0 := by
  rw [jump,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,
    partial_eq,partial_eq,mul_comm t]
  exact (primitive_lip hs _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (radius_bound _ _ ht.le)
      (mul_nonneg (by norm_num) kappa_pos.le))

lemma jump_at (a r s : ℝ) : Tendsto (jump a r s (rate a)) (𝓝[>] 0) (𝓝 (peak s (rate a))) := by
  have he : 2*spec a r s 0 = peak s (rate a) := by simp [spec,wave,level,peak]
  rw [←he]
  apply (primitive_deriv a r s 0).tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [jump,partial_eq,partial_eq,radius_start _ (le_of_lt ht)]
  simp [radius]

lemma jump_away (h : x ≠ rate a) (r s : ℝ) :
    Tendsto (jump a r s x) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun t : ℝ => x+t^2/2) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).div_const 2).const_add x
  have hu : HasDerivAt (fun t : ℝ => radius (rate a) (x+t^2/2)) 0 0 := by
    have hz : 2*(x+(0:ℝ)^2/2-rate a) ≠ 0 := by simp [sub_ne_zero.mpr h]
    simpa only [mul_zero,zero_div,radius] using
      (((hd.sub_const (rate a)).const_mul 2).sqrt hz)
  have hv := (primitive_deriv a r s _).comp 0 hu
  rw [mul_zero] at hv
  unfold jump
  simpa only [smul_eq_mul,Function.comp_def,zero_add,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div,add_zero,partial_eq] using hv.tendsto_slope_zero_right

lemma jump_limit (a r s x : ℝ) :
    Tendsto (jump a r s x) (𝓝[>] 0) (𝓝 (if x = rate a then peak s x else 0)) := by
  split_ifs with h
  · subst x
    exact jump_at a r s
  exact jump_away h _ _

lemma partial_bound (hs : 0 < s) (a r x : ℝ) : ‖partialSpec a r s x‖ ≤ normCap s := by
  rw [partialSpec,Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (cap_bound hs a r))
  exact setIntegral_le_integral (spec_int hs _ _).abs (ae_of_all _ fun _ => abs_nonneg _)


end MMSE
