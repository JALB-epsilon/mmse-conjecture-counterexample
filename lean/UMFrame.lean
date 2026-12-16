import UJLimit

/-! # Uniformity on moving frequency boxes -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

abbrev Param := ℝ × ℂ

def Box (B T : ℝ) (p : Param) :=
  |p.2.re-p.1^2/π| ≤ T ∧ |p.2.im| ≤ B

def frame (B T : ℝ) : Filter Param := comap Prod.fst atTop ⊓ 𝓟 {p | Box B T p}

variable {B T : ℝ}

instance : (frame B T).IsCountablyGenerated := by unfold frame; infer_instance

lemma frame_out {P : Param → Prop} (h : ∀ᶠ p in frame B T, P p) :
    ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.re-N^2/π| ≤ T → |ζ.im| ≤ B → P (N,ζ) := by
  rw [frame,eventually_inf_principal,eventually_comap] at h
  exact h.mono fun N hN ζ hr hi => hN (N,ζ) rfl ⟨hr,hi⟩

lemma frame_N : Tendsto Prod.fst (frame B T) atTop := tendsto_inf_left tendsto_comap

lemma frame_pos : ∀ᶠ p in frame B T, 0 < p.1 := frame_N.eventually (eventually_gt_atTop 0)

lemma frame_box : ∀ᶠ p in frame B T, Box B T p :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

lemma frame_sq : Tendsto (fun p : Param => p.1^2) (frame B T) atTop :=
  (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp frame_N

lemma frame_window : ∀ᶠ p in frame B T, Window B p.1 p.2 := by
  filter_upwards [frame_box,frame_N.eventually (eventually_ge_atTop 10000),
    frame_sq.eventually (eventually_ge_atTop (100*π*T))] with p hp hn hs
  refine ⟨hn,?_,hp.2⟩
  have he := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hp.1).2 Real.pi_pos.le
  rw [mul_sub,mul_div_cancel₀ _ Real.pi_pos.ne'] at he
  linarith

lemma Box.expo_bound {p : Param} (h : Box B T p) :
    ‖expo p.2 - (p.1:ℂ)^2 * (-I/π)‖ ≤ B+T+1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,expo_re,expo_im,← Complex.ofReal_pow,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.div_ofReal_re,
    Complex.div_ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  have he : |-p.2.re - (p.1^2 * (-1/π) + 0 * (-0/π))| ≤ T := by
    rw [show -p.2.re - (p.1^2 * (-1/π) + 0 * (-0/π)) = -(p.2.re-p.1^2/π) by ring,abs_neg]
    exact h.1
  have hi := abs_sub_le p.2.im 0 (1/2)
  norm_num at hi he ⊢
  erw [zero_div,mul_zero,sub_zero]
  linarith [h.2]

lemma frame_expo :
    Tendsto (fun p : Param => expo p.2 / (p.1:ℂ)^2) (frame B T) (𝓝 (-I/π)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (frame_sq.const_div_atTop (B+T+1))
  filter_upwards [frame_pos,frame_box] with p hp hb
  have hn : (p.1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [div_sub' (pow_ne_zero 2 hn),norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hb.expo_bound (sq_nonneg _)

lemma args_eq {N : ℝ} (hN : 0 < N) (ζ : ℂ) :
    args N ζ =
      ((N:ℂ)⁻¹ / (1-π*I*(N:ℂ)⁻¹), expo ζ / (N:ℂ)^2 / (1-π*I*(N:ℂ)⁻¹)) := by
  have hn := Complex.ofReal_ne_zero.mpr hN.ne'
  have he : 1-π*I*(N:ℂ)⁻¹ = offset N / N := by
    rw [offset,sub_div,div_self hn,div_eq_mul_inv]
  rw [he,args]
  congr 1 <;> rw [div_div_eq_mul_div] <;> field_simp

lemma frame_args :
    Tendsto (fun p : Param => args p.1 p.2) (frame B T) (𝓝 origin) := by
  have hi : Tendsto (fun p : Param => (p.1:ℂ)⁻¹) (frame B T) (𝓝 0) := by
    simpa only [Pi.inv_apply,Complex.ofReal_inv,Complex.ofReal_zero]
      using ((frame_N (B:=B) (T:=T)).inv_tendsto_atTop).ofReal
  have hu : Tendsto (fun p : Param => 1-π*I*(p.1:ℂ)⁻¹) (frame B T) (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using (hi.const_mul (π*I)).const_sub 1
  have ht := (hi.div hu one_ne_zero).prodMk_nhds (frame_expo.div hu one_ne_zero)
  rw [zero_div,div_one] at ht
  exact ht.congr' (frame_pos.mono fun p hp => (args_eq hp p.2).symm)

lemma frame_segment :
    Tendsto (fun p : Param => normal p.1 p.2 * segment p.1 p.2)
      (frame B T) (𝓝 amplitude) :=
  segment_limit frame_N frame_args

end MMSE.Inverse.Mellin
