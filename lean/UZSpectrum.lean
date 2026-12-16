import UZSetup

/-! # Real projection of a finite complex synthesis -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Assembly

open Complex (I)

variable {m n : ℕ} {d H L N x y r ω : ℝ} {p : Pattern m d} {f : ℝ → ℝ}

open scoped ComplexConjugate

def phase (y ω : ℝ) : ℂ := Complex.exp (-I*y*ω)

lemma phase_norm (y ω : ℝ) : ‖phase y ω‖ = 1 := by simp [phase,Complex.norm_exp]

lemma phase_reflect (y ω : ℝ) : conj (phase y (-ω)) = phase y ω := by
  simp only [phase,← Complex.exp_conj,map_mul,map_neg,Complex.ofReal_neg,Complex.conj_I,
    Complex.conj_ofReal]
  ring_nf

lemma reflect (f : ℝ → ℝ) (ω : ℝ) : conj (spec f (-ω)) = spec f ω := by
  erw [spec,spec,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul,← Complex.exp_conj,map_neg,Complex.ofReal_neg,
    Complex.conj_I,Complex.conj_ofReal]
  ring_nf

lemma reflected_score (p : Pattern m d) (N ω : ℝ) :
    conj (p.score N ((-ω:ℝ):ℂ)) = p.score N ω := reflect (p.diff N) ω

lemma spec_translate (f : ℝ → ℝ) (y ω : ℝ) :
    spec (fun x => f (x-y)) ω = phase y ω * spec f ω := by
  erw [spec,← integral_add_right_eq_self (fun x : ℝ =>
    Complex.exp (-I * ω * x) * (f (x-y):ℂ)) y,spec,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [add_sub_cancel_right,phase,← mul_assoc,← Complex.exp_add,Complex.ofReal_add]
  ring_nf

lemma spec_scale (f : ℝ → ℝ) (r ω : ℝ) :
    spec (fun x => r*f x) ω = r*spec f ω := by
  simp only [spec,Complex.ofReal_mul]
  erw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

lemma spec_sum (S : Finset (Fin n)) (g : Fin n → ℝ → ℝ) (hg : ∀ i, Integrable (g i)) (ω : ℝ) :
    spec (fun x => ∑ i ∈ S, g i x) ω = ∑ i ∈ S, spec (g i) ω := by
  simp only [spec,Complex.ofReal_sum,Finset.mul_sum]
  exact integral_finset_sum S fun i _ => spec_int (hg i) ω

variable (p) (N t : Fin n → ℝ) (w : Fin n → ℂ)

def signal (p : Pattern m d) (N t : Fin n → ℝ) (w : Fin n → ℂ)
    (S : Finset (Fin n)) (ω : ℝ) :=
  ∑ i ∈ S, (w i * phase (t i) ω) * p.score (N i) ω

def realPart (w : Fin n → ℂ) (i : Fin n) := ((w i).re:ℂ)

lemma symmetrize (f : ℝ → ℝ) (S : Finset (Fin n)) (ω : ℝ) :
    spec f ω - signal p N t (realPart w) S ω =
      ((spec f ω - signal p N t w S ω) + conj (spec f (-ω) - signal p N t w S (-ω)))/2 := by
  have h : signal p N t w S ω + conj (signal p N t w S (-ω)) =
      2 * signal p N t (realPart w) S ω := by
    simp only [signal,map_sum,map_mul,phase_reflect,reflected_score,← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul,← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,realPart]
    ring
  rw [map_sub,reflect]
  linear_combination h/2

lemma symmetric_bound (f : ℝ → ℝ) (S : Finset (Fin n)) (b : ℝ)
    (h : ∀ ω, cost ω * ‖spec f ω - signal p N t w S ω‖ ≤ b) (ω : ℝ) :
    cost ω * ‖spec f ω - signal p N t (realPart w) S ω‖ ≤ b := by
  rw [symmetrize,norm_div,Complex.norm_ofNat,mul_div_assoc',div_le_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (cost_pos ω).le).trans ?_
  have hn := h (-ω)
  rw [show cost (-ω) = cost ω by simp [cost]] at hn
  rw [mul_add,Complex.norm_conj]
  linarith only [h ω,hn]


def terms (p : Pattern m d) (N t : Fin n → ℝ) (w : Fin n → ℂ)
    (S : Finset (Fin n)) (x : ℝ) :=
  ∑ i ∈ S, -(w i).re * p.diff (N i) (x-t i)

variable {p N t w}

lemma terms_fourier (h : ∀ i, Small (p.diff (N i)) (Real.exp (N i/50000)))
    (t : Fin n → ℝ) (w : Fin n → ℂ) (S : Finset (Fin n)) :
    Continuous (terms p N t w S) ∧ Integrable (terms p N t w S) ∧
    ∀ ω : ℝ, spec (terms p N t w S) ω = -signal p N t (realPart w) S ω := by
  let g (i : Fin n) (x : ℝ) := -(w i).re * p.diff (N i) (x-t i)
  have hi (i : Fin n) : Integrable (g i) :=
    ((h i).int.comp_sub_right (t i)).const_mul _
  refine ⟨continuous_finset_sum S (fun i _ => continuous_const.mul
    ((h i).cont.comp (continuous_id'.sub continuous_const))),
    integrable_finset_sum S (fun i _ => hi i),fun ω => ?_⟩
  change spec (fun x => ∑ i ∈ S, g i x) ω = _
  rw [spec_sum S g hi,signal,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g
  rw [spec_scale,spec_translate,Complex.ofReal_neg,neg_mul,← mul_assoc,realPart]
  rfl

end Assembly

end Inverse

end MMSE
