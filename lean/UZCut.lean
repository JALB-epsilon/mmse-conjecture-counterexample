import UZSpectrum

/-! # Control of the real coefficients omitted at the lower cutoff -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Assembly

open Complex (I)

variable {m n : ℕ} {d H L N x y r ω : ℝ} {p : Pattern m d} {f : ℝ → ℝ}

def kept (L : ℝ) (w : Fin n → ℂ) := Finset.univ.filter fun i => Real.exp (-2000*L) ≤ |(w i).re|

lemma count_le (S : Finset (Fin n)) : (S.card:ℝ) ≤ n := by
  exact_mod_cast (show S.card ≤ n by simpa using S.card_le_univ)

variable {N t : Fin n → ℝ} {w : Fin n → ℂ}

lemma kept_floor {i : Fin n} (hi : i ∈ kept L w) :
    Real.exp (-2000*L) ≤ |(w i).re| := (Finset.mem_filter.mp hi).2

lemma discarded_cap {i : Fin n} (hi : i ∈ (kept L w)ᶜ) :
    |(w i).re| ≤ Real.exp (-2000*L) := by
  exact le_of_not_ge fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

lemma discarded (hL : 1 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100))
    (hN : ∀ i, N i ≤ 500*L)
    (hs : ∀ i, Small (p.diff (N i)) (Real.exp (N i/50000)))
    (t : Fin n → ℝ) (w : Fin n → ℂ) (ω : ℝ) :
    cost ω * ‖signal p N t (realPart w) (kept L w)ᶜ ω‖ ≤ Real.exp (-1999*L) := by
  let S := (kept L w)ᶜ
  have hb := (count_le S).trans hn
  unfold signal
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (cost_pos ω).le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g:=fun _ => Real.exp (-2000*L)*Real.exp (L/100))
    (fun i hi => ?_)).trans ?_
  · rw [norm_mul,norm_mul,phase_norm,mul_one,realPart,Complex.norm_real,Real.norm_eq_abs,
      mul_left_comm]
    have he : cost ω * ‖p.score (N i) ω‖ ≤ Real.exp (L/100) :=
      (hs i).bound ω |>.trans (Real.exp_le_exp.mpr (by linarith only [hN i]))
    exact mul_le_mul (discarded_cap hi) he (mul_nonneg (cost_pos ω).le (norm_nonneg _))
      (Real.exp_pos _).le
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hL]

lemma remaining_error (hL : 1 ≤ L) :
    Real.exp (-2200*L) + Real.exp (-1999*L) ≤ Real.exp (-1500*L) := by
  have h₀ : Real.exp (-2200*L) ≤ Real.exp (-1999*L) :=
    Real.exp_le_exp.mpr (by linarith only [hL])
  have h₁ : 2 ≤ Real.exp (499*L) := by linarith only [Real.add_one_le_exp (499*L),hL]
  refine le_trans (b:=2*Real.exp (-1999*L)) (by linarith only [h₀]) ?_
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

lemma kept_small (hL : 1 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100))
    (hN : ∀ i, N i ≤ 500*L)
    (hs : ∀ i, Small (p.diff (N i)) (Real.exp (N i/50000)))
    (hf : Small f (Real.exp (-L)))
    (ha : ∀ ω : ℝ, cost ω * ‖spec f ω - signal p N t w Finset.univ ω‖ ≤ Real.exp (-2200*L)) :
    Small (f + terms p N t w (kept L w)) (Real.exp (-1500*L)) := by
  obtain ⟨hc,hi,he⟩ := terms_fourier hs t w (kept L w)
  refine ⟨hf.cont.add hc,hf.int.add hi,fun ω => ?_⟩
  have hx : signal p N t (realPart w) (kept L w) ω +
      signal p N t (realPart w) (kept L w)ᶜ ω =
      signal p N t (realPart w) Finset.univ ω :=
    Finset.sum_add_sum_compl _ _
  have hh := symmetric_bound p N t w f Finset.univ _ ha ω
  rw [spec_add hf.int hi,he,show spec f ω + -signal p N t (realPart w) (kept L w) ω =
    (spec f ω - signal p N t (realPart w) Finset.univ ω) +
    signal p N t (realPart w) (kept L w)ᶜ ω by rw [← hx]; ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (cost_pos ω).le).trans ?_
  rw [mul_add]
  exact (add_le_add hh (discarded hL hn hN hs t w ω)).trans (remaining_error hL)

end Assembly

end Inverse

end MMSE
