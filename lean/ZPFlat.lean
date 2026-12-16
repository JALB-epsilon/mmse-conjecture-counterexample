import ZPLeading

/-! # Flatness eliminates each constant obstruction -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Primitive

variable {l : Filter ℝ} {F : ℂ → ℂ → ℂ} {U : Set ℂ} {d C r s : ℝ} {n : ℕ}

lemma Disk.real_step (h : Disk F (closedBall 0 d) d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hU : closedBall (0:ℂ) d ⊆ U) (hR : Regular F n)
    (hr : 0 < r) (hr' : r ≤ d) (hs : 0 < s) (hs' : s ≤ d/2) :
    (∫ t : ℝ in -r..r, gauss s t * residual F (n+1) s t) =
      (∫ t : ℝ in -r..r, gauss s t * residual F n s t) / (s:ℂ) -
      (gauss s r * prim F (n+1) r - gauss s (↑(-r) : ℂ) * prim F (n+1) (↑(-r) : ℂ)) := by
  let f := fun j (t : ℝ) => gauss s t * residual F j s t
  have hi (j : ℕ) : IntervalIntegrable (f j) volume (-r) r :=
    (integrand_cont (h.residual_cont hd hC H hU j) hr hr' hs hs').intervalIntegrable
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hb : ‖(s:ℂ)‖ ≤ d/2 := (Complex.norm_of_nonneg hs.le).trans_le hs'
  have hder : ∀ t ∈ uIcc (-r) r,
      HasDerivAt (fun t : ℝ => gauss s t * prim F (n+1) t)
        (f n t / (s:ℂ) - f (n+1) t) t :=
    fun _ ht => (h.deriv_step hd hC H hU hb hn hR (lift_interval hr hr' ht)).comp_ofReal
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (((hi n).div_const (s:ℂ)).sub (hi (n+1)))
  rw [intervalIntegral.integral_sub ((hi n).div_const _) (hi (n+1))] at heq
  erw [intervalIntegral.integral_div] at heq
  erw [← heq]
  exact (sub_sub_cancel _ _).symm

lemma Disk.flat_start (h : Disk F (closedBall 0 d) d C) (hd : 0 < d)
    (hl : l ≤ 𝓝[>] 0) (hf : Flat l F) : Flat l (residual F 0) := by
  filter_upwards [hf,small hd] with r hr hr'
  intro n
  refine (hr n).congr' ?_
  filter_upwards [(small (half_pos hd)).filter_mono hl] with s hs
  have hb : ‖(s:ℂ)‖ ≤ d/2 := (Complex.norm_of_nonneg hs.1.le).trans_le hs.2
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (gauss s t * ·) (h.residual_zero hd hb (lift_interval hr'.1 hr'.2 ht)).symm

lemma Disk.flat_step (h : Disk F (closedBall 0 d) d C) (hd : 0 < d) (hC : 0 < C)
    (H : Region F U) (hU : closedBall (0:ℂ) d ⊆ U) (hR : Regular F n)
    (hl : l ≤ 𝓝[>] 0) (hf : Flat l (residual F n)) : Flat l (residual F (n+1)) := by
  filter_upwards [hf,small hd] with r hr hr'
  intro j
  have hb := boundary hr'.1.ne' j (prim F (n+1) r)
  have hb' := boundary (neg_ne_zero.mpr hr'.1.ne') j (prim F (n+1) (↑(-r) : ℂ))
  have hlim := (hr (j+1)).sub ((hb.sub hb').mono_left hl)
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [(small (half_pos hd)).filter_mono hl] with s hs
  rw [h.real_step hd hC H hU hR hr'.1 hr'.2 hs.1 hs.2, pow_succ]
  ring

theorem Region.regular [l.NeBot] (H : Region F U) (hl : l ≤ 𝓝[>] 0) (hf : Flat l F) :
    ∀ n, Regular F n := by
  obtain ⟨d,hd,_,hU,C,hC,h⟩ := H.disk H.zero
  have hreg (n : ℕ) (hn : Flat l (residual F n)) : Regular F n :=
    (h.regular_iff hd hC (mem_closedBall_self hd.le) n).mpr
      (flat_zero hl hn (half_pos hd) hd (h.residual_cont hd hC H hU n))
  have hflat (n : ℕ) : Flat l (residual F n) := by
    induction n with
    | zero => exact h.flat_start hd hl hf
    | succ n ih => exact h.flat_step hd hC H hU (hreg n ih) hl ih
  exact fun n => hreg n (hflat n)

end Primitive

end Low

end MMSE
