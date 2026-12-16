import ADContract

/-! # The two remaining leading coefficients separate variance and skew -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

variable {x u : Point} {r q : ℝ}

lemma variance_kernel
    (hd : Stationary (fun t : ℝ => coeff (base x + t • (r,q,u)) 0)) : r = 0 := by
  have h : HasDerivAt (fun t : ℝ => (1+t*r)^2 - 1) (2*r) 0 := by
    convert ((((hasDerivAt_id' (0:ℝ)).mul_const r).const_add 1).pow 2).sub_const 1 using 1
    norm_num
  have he : 2*r = 0 := h.unique (by
    simpa only [Stationary,coeff_zero,base,Prod.fst_add,Prod.smul_fst,smul_eq_mul] using hd)
  linarith only [he]

lemma Contact.skew_kernel (hx : Contact x)
    (hd : Stationary (fun t : ℝ => coeff (base x + t • ((0:ℝ),q,u)) 2)) : q = 0 := by
  have hq := (hasDerivAt_id' (0:ℝ)).mul_const q
  have hx0 := hasDerivAt_pi.mp (line_deriv x u) 0
  have h : HasDerivAt (fun t : ℝ => -((x+t • u) 0*(t*q))-(t*q)^2/2) (-(x 0*q)) 0 := by
    convert (hx0.mul hq).neg.sub ((hq.pow 2).div_const 2) using 1
    simp
  have he : -(x 0*q) = 0 := h.unique (by
    simpa only [Stationary,base,Prod.mk_add_mk,Prod.smul_mk,mul_zero,add_zero,zero_add,
      smul_eq_mul,coeff_two] using hd)
  exact (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left hx.a.ne'

lemma Contact.enhanced_kernel (h : Contact x)
    (hd : ∀ n : ℕ, 3 ≤ n → n ≤ 7 → Stationary (fun t : ℝ => coeff (base (x+t • u)) n)) :
    u = 0 := by
  apply h.raw_kernel
  intro n hn hu
  suffices hs : ∀ k : ℕ, 2 ≤ k → k ≤ 7 →
      Stationary (fun t : ℝ => raw (base (x+t • u)) k) from hs n (by omega) hu
  intro k hk hu
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [raw_two]
    exact hasDerivAt_const _ _
  | succ k hk ih =>
    have hh := (hd (k+1) (by omega) hu).sub ((ih (by omega)).cmul (1^2 + 1))
    simp only [coeff,enhance,base,add_sub_cancel_right] at hh
    exact hh

lemma Contact.coeff_kernel (h : Contact x) (v : Params)
    (hd : ∀ n : ℕ, n ≤ 7 → n ≠ 1 → Stationary (fun t : ℝ => coeff (base x+t • v) n)) :
    v = 0 := by
  rcases v with ⟨r,q,u⟩
  have hr := variance_kernel (hd 0 (by decide) (by decide))
  subst r
  have hq := h.skew_kernel (hd 2 (by decide) (by decide))
  subst q
  have hu : u = 0 := by
    apply h.enhanced_kernel
    intro n hn hu
    simpa only [base,Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero] using
      hd n hu (by omega)
  subst u
  rfl

end Design

end Three

end MMSE
