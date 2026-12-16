import NMCoefficients

/-! # A subcritical Gaussian bound for the posterior risk integrand -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Mix
open Component

namespace Bounds

variable {n : ℕ} {A : Mix n} {s : ℂ} {B C δ : ℝ}

lemma mean_bound (h : A.Bounds s B C) (z : ℝ) (i : Fin n) :
    ‖mean (A.b i) (A.x i) s z‖ ≤ C*(1+|z|) := by
  unfold mean
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_right (h.quad_norm i) (abs_nonneg z))
    (h.lin_norm i)).trans_eq (by ring)

lemma first_bound (h : A.Bounds s B C) (z : ℝ) :
    ‖A.first s z‖ ≤ A.envelope s z * (C*(1+|z|)) := by
  rw [first,envelope,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.mean_bound z i) (norm_nonneg _)

lemma second_bound (h : A.Bounds s B C) (z : ℝ) :
    ‖A.moment2 s z‖ ≤ A.envelope s z * (C+(C*(1+|z|))^2) := by
  rw [moment2,envelope,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add (h.quad_norm i) ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.mean_bound z i) 2

lemma Q_bound (h : A.Bounds s B C) (z : ℝ)
    (hg : A.envelope s z ≤ 2*‖A.likelihood s z‖) :
    ‖A.Q s z‖ ≤ A.envelope s z * (C+3*(C*(1+|z|))^2) := by
  let M := C*(1+|z|)
  have hp := A.envelope_pos s z
  have hi : ‖A.first s z ^ 2 / A.likelihood s z‖ ≤ A.envelope s z * (2*M^2) := by
    rw [norm_div,norm_pow,div_le_iff₀ (norm_pos_iff.mpr (A.likelihood_ne hg))]
    calc
      _ ≤ (A.envelope s z * M)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h.first_bound z) 2
      _ = A.envelope s z * (A.envelope s z * M^2) := by ring
      _ ≤ 2*‖A.likelihood s z‖ * (A.envelope s z * M^2) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by ring
  unfold Q
  refine (norm_sub_le _ _).trans ((add_le_add (h.second_bound z) hi).trans_eq ?_)
  unfold M
  ring

private lemma linear_absorb (hδ : 0 < δ) (C z : ℝ) :
    C * |z| ≤ δ*z^2 + C^2/(4*δ) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have he : δ^2*|z|^2 = δ^2*z^2 := by rw [sq_abs]
  linarith [sq_nonneg (2*δ*|z|-C)]

lemma envelope_bound (h : A.Bounds s B C) (hδ : 0 < δ) (z : ℝ) :
    A.envelope s z ≤ Real.exp (C+C^2/(4*δ)+(B+δ)*z^2) := by
  let E := Real.exp (C+C^2/(4*δ)+(B+δ)*z^2)
  calc
    _ ≤ ∑ i, A.w i * E := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [atom,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (A.pos i),
        part,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (A.pos i).le
      unfold E
      rw [Real.exp_le_exp,re_phase]
      have hl : (linear (A.b i) (A.x i) s).re * z ≤ C * |z| := by
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((Complex.abs_re_le_norm _).trans (h.lin_norm i)) (abs_nonneg _)
      linarith [mul_le_mul_of_nonneg_right (h.quad_re i) (sq_nonneg z),
        (Complex.re_le_norm _).trans (h.free_norm i),linear_absorb hδ C z]
    _ = _ := by rw [← Finset.sum_mul,A.total,one_mul]

private lemma poly_absorb (hδ : 0 < δ) (hC : 0 < C) (z : ℝ) :
    C+3*(C*(1+|z|))^2 ≤ (C+6*C^2+6*C^2/δ)*Real.exp (δ*z^2) := by
  have hi : (1+|z|)^2 ≤ 2+2*z^2 := by linarith [sq_abs z,sq_nonneg (|z|-1)]
  have he := Real.one_le_exp_iff.mpr (show 0 ≤ δ*z^2 by positivity)
  have hl : δ*z^2 ≤ Real.exp (δ*z^2) := by linarith [Real.add_one_le_exp (δ*z^2)]
  calc
    _ ≤ C+6*C^2+6*C^2*z^2 := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg C)]
    _ = (C+6*C^2)*1 + (6*C^2/δ)*(δ*z^2) := by field_simp
    _ ≤ (C+6*C^2)*Real.exp (δ*z^2) + (6*C^2/δ)*Real.exp (δ*z^2) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left hl (by positivity))
    _ = _ := by ring

theorem bound (h : A.Bounds s B C) (hδ : 0 < δ) (hC : 0 < C) (z : ℝ)
    (hg : A.envelope s z ≤ 2*‖A.likelihood s z‖) :
    ‖A.Q s z‖ ≤ (Real.exp (C+C^2/(4*δ))*(C+6*C^2+6*C^2/δ)) *
      Real.exp ((B+2*δ)*z^2) := by
  apply (h.Q_bound z hg).trans
  refine (mul_le_mul (h.envelope_bound hδ z) (poly_absorb hδ hC z) (by positivity)
    (by positivity)).trans_eq ?_
  rw [show (B+2*δ)*z^2 = (B+δ)*z^2 + δ*z^2 by ring,
    Real.exp_add ((B+δ)*z^2),Real.exp_add (C+C^2/(4*δ))]
  ring

end Bounds

end MMSE.SamplingLaw.Mix
