import UGStep

/-! # Uniform exponential estimates at the separation scale -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}


lemma exp_large (hL : 10^12 ≤ L) : 10^9*L ≤ Real.exp (L/6) := by
  have h₁ : 0 ≤ L := by linarith
  have h₂ : L/12 ≤ Real.exp (L/12) := by linarith only [Real.add_one_le_exp (L/12)]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [sq (Real.exp _),← Real.exp_add,show L/12 + L/12 = L/6 by ring] at h₃
  nlinarith only [h₃,mul_le_mul_of_nonneg_right hL h₁]

lemma cost_le_exp (hL : 10^12 ≤ L) (hb : a ≤ L) :
    a * (5000*L)^4 ≤ Real.exp (5*L) := by
  have hl : 0 ≤ L := by linarith
  have hh : 5000*L ≤ Real.exp L := by
    have h := (exp_large hL).trans (Real.exp_le_exp.mpr (show L/6 ≤ L by linarith))
    linarith only [h,hl]
  have hc : a ≤ Real.exp L := by linarith only [hb,Real.add_one_le_exp L]
  refine (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hh 4) (by positivity)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  norm_num
  ring_nf

lemma normalized_low (hL : 10^12 ≤ L) (hu : 0 < u) (ht : u ≤ Real.exp (-L/3)) :
    √u * radius L ≤ Real.exp (-L/10) := by
  have ht' : √u ≤ Real.exp (-L/6) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
    rw [Real.sq_sqrt hu.le,sq,← Real.exp_add,show -L/6 + -L/6 = -L/3 by ring]
    exact ht
  refine (mul_le_mul_of_nonneg_right ht' (Real.exp_pos (3*L/50)).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma small_signal (hL : 10^12 ≤ L) (hm : 1000000 ≤ m) (hu : 0 < u)
    (ht : u ≤ Real.exp (-L/3)) :
    Real.exp (5*L) * (√u * radius L)^m ≤ Real.exp (-20000*L) * min u u⁻¹ := by
  have hl : 0 ≤ L := by linarith
  have h1 := ht.trans (Real.exp_le_one_iff.mpr (show -L/3 ≤ 0 by linarith))
  rw [min_eq_left (h1.trans ((one_le_inv₀ hu).mpr h1))]
  have hpos : 0 ≤ √u * radius L := by unfold radius; positivity
  have hs := pow_le_pow_left₀ hpos (normalized_low hL hu ht) (m-2)
  rw [← Real.exp_nat_mul] at hs
  have hm' : 300000 ≤ ((m-2:ℕ):ℝ) := by exact_mod_cast (by omega : 300000 ≤ m-2)
  have h₂ : (√u * radius L)^2 = u * Real.exp (3*L/25) := by
    rw [mul_pow,Real.sq_sqrt hu.le,radius,sq,← Real.exp_add]
    ring_nf
  calc
    _ = Real.exp (5*L) * ((√u * radius L)^2 * (√u * radius L)^(m-2)) := by
      rw [← pow_add,show 2 + (m-2) = m by omega]
    _ ≤ Real.exp (5*L) * ((u*Real.exp (3*L/25)) * Real.exp (((m-2:ℕ):ℝ)*(-L/10))) := by
      rw [h₂]
      gcongr
    _ = Real.exp (5*L+3*L/25+((m-2:ℕ):ℝ)*(-L/10))*u := by rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ _ := by
      gcongr
      nlinarith only [hl,mul_le_mul_of_nonneg_right hm' hl]



lemma large_signal (hL : 10^12 ≤ L) (hu : 0 < u) (ht : Real.exp (-L/3) ≤ u) :
    Real.exp (5*L) * Real.exp (-u * distance L ^ 2 / 128) ≤
      Real.exp (-20000*L) * min u u⁻¹ := by
  have hl : 0 ≤ L := by linarith
  have hv : 10^9*L ≤ u * distance L ^ 2 := by
    refine (exp_large hL).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right ht (sq_nonneg (distance L))))
    rw [distance,sq,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have haux : 256 ≤ distance L ^ 2 := by
    rw [distance,sq,← Real.exp_add]
    linarith only [Real.add_one_le_exp (L/4+L/4),hL]
  have hw := mul_le_mul_of_nonneg_left haux hu.le
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le,← Real.exp_add]
  refine le_min ?_ ((le_mul_inv_iff₀ hu).mpr ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hv,hl]
  refine le_trans (mul_le_mul_of_nonneg_left (show u ≤ Real.exp u by
    linarith only [Real.add_one_le_exp u]) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hv,hw,hl]


end Placement

end Inverse

end MMSE
