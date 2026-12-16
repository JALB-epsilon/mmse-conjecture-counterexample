import AZSystem

/-! # Invertibility of the augmented contact equations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design

lemma skew_zero {x u : Point} {q : ℝ} (hx : 0 < x 0)
    (hd : Stationary (fun t : ℝ => coeff (base x + t • ((0:ℝ),q,u)) 2)) : q = 0 := by
  have hq := (hasDerivAt_id' (0:ℝ)).mul_const q
  have hx0 := hasDerivAt_pi.mp (line_deriv x u) 0
  have h : HasDerivAt (fun t : ℝ => -((x+t • u) 0*(t*q))-(t*q)^2/2) (-(x 0*q)) 0 := by
    convert (hx0.mul hq).neg.sub ((hq.pow 2).div_const 2) using 1
    simp
  have he : -(x 0*q) = 0 := h.unique (by
    simpa only [Stationary,base,Prod.mk_add_mk,Prod.smul_mk,mul_zero,add_zero,zero_add,
      smul_eq_mul,coeff_two] using hd)
  exact (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left hx.ne'

variable {x u : Nine}

lemma raw_origin (x : Nine) (n : ℕ) : raw (reduce (origin x)) n = delta x n :=
  raw_base (trunk x) n

lemma Certificate.Contact.initial (h : Certificate.Contact x) (j : Fin 6) :
    coeff (reduce (origin x)) (degree j) = 0 := by
  have hn := degree_le j
  generalize degree j = n at hn ⊢
  cases n with
  | zero => rw [coeff,enhance,raw_origin,h.matched _ (by decide)]
  | succ n =>
    rw [coeff,enhance,raw_origin,raw_origin,h.matched _ (by omega),h.matched _ (by omega)]
    ring

lemma delta_stationary
    (hd : ∀ n : ℕ, n ≤ 6 → n ≠ 1 →
      Stationary (fun t : ℝ => coeff (reduce (origin (x+t • u))) n)) :
    ∀ n : ℕ, 2 ≤ n → n ≤ 6 → Stationary (fun t : ℝ => delta (x+t • u) n) := by
  intro k hk hu
  simp only [← raw_origin]
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [reduce_origin,raw_two]
    exact hasDerivAt_const _ _
  | succ k hk ih =>
    have hh := (hd (k+1) hu (by omega)).sub ((ih (by omega)).cmul (1^2 + 1))
    simp only [coeff,enhance,reduce,origin,add_sub_cancel_right] at hh
    exact hh

lemma Certificate.Contact.origin_kernel (h : Certificate.Contact x)
    (hd : ∀ n : ℕ, n ≤ 6 → n ≠ 1 →
      Stationary (fun t : ℝ => coeff (reduce (origin (x+t • u))) n))
    (hr : ∀ j, Stationary (fun t : ℝ => roots (origin (x+t • u)) j))
    (hg : Stationary (fun t : ℝ => signedGap (origin (x+t • u)))) :
    u = 0 := by
  have hh := delta_stationary hd
  simp only [roots,origin_left,origin_right] at hr
  simp only [signedGap,origin,one_mul] at hg
  refine h.kernel fun i => ?_
  fin_cases i
  · exact hh 3 (by decide) (by decide)
  · exact hh 4 (by decide) (by decide)
  · exact hh 5 (by decide) (by decide)
  · exact hh 6 (by decide) (by decide)
  · exact hr 0
  · exact hr 1
  · exact hr 2
  · exact hr 3
  exact hg

lemma Certificate.Contact.augmented_kernel (h : Certificate.Contact x) (v : Coords)
    (hd : ∀ n : ℕ, n ≤ 6 → n ≠ 1 →
      Stationary (fun t : ℝ => coeff (reduce (origin x+t • v)) n))
    (hr : ∀ j, Stationary (fun t : ℝ => roots (origin x+t • v) j))
    (hg : Stationary (fun t : ℝ => signedGap (origin x+t • v))) : v = 0 := by
  rcases v with ⟨r,q,u⟩
  have h₁ := variance_kernel (x:=trunk x) (q:=q) (u:=trunk u) (r:=r)
    (hd 0 (by decide) (by decide))
  subst r
  have h₂ := skew_zero (x:=trunk x) (u:=trunk u) (q:=q) h.positions.1
    (hd 2 (by decide) (by decide))
  subst q
  have hv (t : ℝ) : origin x + t • ((0:ℝ),(0:ℝ),u) = origin (x + t • u) := by
    simp [origin]
  simp only [hv] at hd hr hg
  have hu := h.origin_kernel hd hr hg
  subst u
  rfl


end Sharp

end Three

end MMSE
