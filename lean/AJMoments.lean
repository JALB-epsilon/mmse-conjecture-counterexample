import AJLaw

/-! # Scaled moments of the Jacobi law -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Spectrum

variable {p q : Triple ℝ} (A : Spectrum p) (B : Spectrum q)


def raw (n : ℕ) := ∑ x ∈ A.S, (p.w x:ℂ) * (x:ℂ)^n

lemma site_identity {x : ℝ} (hx : x ∈ A.S) (n : ℕ) :
    (D:ℂ)^2 * ((D:ℂ)*x)^n =
      (D:ℂ)^2 * (Table.jac p.scaled n).1 +
      (Table.jac p.scaled n).2.1 * ((D:ℂ)*x) +
      (Table.jac p.scaled n).2.2 * ((D:ℂ)^2*p.quad x) := by
  let X := (D:ℂ)*x
  let Q := (D:ℂ)^2*p.quad x
  have hq : X^2 = D^2 + p.scaled.a*X + Q := by
    unfold X Q Triple.scaled Triple.quad
    push_cast
    ring
  have hc : X*Q = p.scaled.b*X + p.scaled.c*Q := by
    have hh := congrArg (fun y : ℝ => (y:ℂ)) (A.eq_zero hx)
    change (p.cubic x:ℂ) = (↑(0:ℝ):ℂ) at hh
    rw [Triple.cubic] at hh
    push_cast at hh
    unfold X Q Triple.scaled
    linear_combination (D:ℂ)^3 * hh
  change (D:ℂ)^2 * X^n =
    (D:ℂ)^2 * (Table.jac p.scaled n).1 + (Table.jac p.scaled n).2.1*X +
    (Table.jac p.scaled n).2.2*Q
  induction n with
  | zero => simp [Table.jac]
  | succ n ih =>
    rw [pow_succ X n,← mul_assoc _ (X^n) X,ih,Table.jac]
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (Table.jac p.scaled n).2.1 * hq + (Table.jac p.scaled n).2.2 * hc

lemma raw_jac (n : ℕ) : (D:ℂ)^n * A.raw n = (Table.jac p.scaled n).1 := by
  have h0 : ∑ x ∈ A.S, (p.w x:ℂ) = 1 := by exact_mod_cast A.total
  have h1 : ∑ x ∈ A.S, (p.w x:ℂ) * x = 0 := by exact_mod_cast A.mean
  have h2 : ∑ x ∈ A.S, (p.w x:ℂ) * (p.quad x:ℂ) = 0 := by exact_mod_cast A.quadratic
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast D_pos.ne'
  let t := Table.jac p.scaled n
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  calc
    _ = ∑ x ∈ A.S, (p.w x:ℂ) * ((D:ℂ)^2 * ((D:ℂ)*x)^n) := by
      rw [raw,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_pow]
      ring
    _ = (D:ℂ)^2*t.1 * (∑ x ∈ A.S, (p.w x:ℂ)) +
        t.2.1 * D * (∑ x ∈ A.S, (p.w x:ℂ) * x) +
        t.2.2 * (D:ℂ)^2 * (∑ x ∈ A.S, (p.w x:ℂ) * (p.quad x:ℂ)) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [A.site_identity hx n]
      unfold t
      ring
    _ = _ := by rw [h0,h1,h2,mul_zero,mul_zero,add_zero,add_zero,mul_one]

lemma raw_moments {n : ℕ} (hn : n ≤ 18) :
    Table.moments p.scaled n = (D:ℂ)^n * A.raw n := by
  rw [Table.moments_apply _ hn,A.raw_jac]


end Spectrum

end Three

end MMSE
