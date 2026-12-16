import MTest

/-! # Local comparison of two Laplace spectra -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

namespace Mixture
variable (P : Mixture ι)

def linear (hs : 0 < s) (hh : 0 < h) : Test →ₗ[ℝ] ℝ where
  toFun g := ∑' i, P.w i*readout hh (P.a i) (P.r i) s g
  map_add' f g := by
    rw [←(P.sum_readout hs hh f).tsum_add (P.sum_readout hs hh g)]
    apply tsum_congr
    intro i
    simp only [readout,ContinuousMap.add_apply,mul_add,
      integral_add (readout_int hs hh _ _ f) (readout_int hs hh _ _ g)]
  map_smul' c f := by
    rw [RingHom.id_apply,smul_eq_mul,←tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [readout,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm _ c,integral_const_mul]

lemma linear_bound (hs : 0 < s) (hh : 0 < h) (g : Test) :
    ‖P.linear hs hh g‖ ≤ ((∑' i, P.w i)*normCap s)*‖g‖ := by
  rw [mul_assoc,←tsum_mul_right]
  apply (norm_tsum_le_tsum_norm (P.sum_readout hs hh g).norm).trans
  apply (P.sum_readout hs hh g).norm.tsum_le_tsum _ (P.summable.mul_right _)
  intro i
  rw [norm_mul,Real.norm_eq_abs (P.w i),abs_of_pos (P.w_pos i)]
  exact mul_le_mul_of_nonneg_left (readout_bound hs hh _ _ g) (P.w_pos i).le

def action (hs : 0 < s) (hh : 0 < h) : Action :=
  (P.linear hs hh).mkContinuous _ (P.linear_bound hs hh)

lemma action_apply (hs : 0 < s) (hh : 0 < h) (g : Test) :
    P.action hs hh g = ∑' i, P.w i*readout hh (P.a i) (P.r i) s g := rfl

lemma action_pow (hs : 0 < s) (hh : 0 < h) (n : ℕ) :
    P.action hs hh (coord^n) = P.value (s+h*n) := by
  simp only [action_apply,readout_pow,value]

variable {P} {Q : Mixture κ}

lemma action_local (hs : 0 < s) (hh : 0 < h) (hc : 0 ≤ C)
    (hb : ∀ n : ℕ, |P.value (s+h*n)-Q.value (s+h*n)| ≤ C*Real.exp (-h*T)^n)
    (hq : (Real.exp 1+1)*Real.exp (-h*T) < q)
    (g : Test) (hg : ∀ x : I, x.val ≤ q → g x = 0) :
    P.action hs hh g = Q.action hs hh g := by
  apply sub_eq_zero.mp
  apply local_zero (F:=P.action hs hh-Q.action hs hh) (Real.exp_pos _).le hc _ hq hg
  simpa only [ContinuousLinearMap.sub_apply,action_pow] using hb

lemma stride (hh : 0 < h) (hx : x < T) :
    ∃ k : ℕ, 0 < h*k ∧ (Real.exp 1+1)*Real.exp (-(h*k)*T) < Real.exp (-(h*k)*x) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 ((Real.exp 1+1)/(h*(T-x))))
  obtain ⟨hp,hk'⟩ := max_lt_iff.mp hk
  refine ⟨k,mul_pos hh hp,?_⟩
  rw [←lt_div_iff₀ (Real.exp_pos _),←Real.exp_sub]
  have ht := (div_lt_iff₀ (by exact mul_pos hh (sub_pos.mpr hx))).mp hk'
  linarith [Real.add_one_le_exp (-(h*k)*x- -(h*k)*T)]

lemma large_stride (hh : 0 < h) (hs : 0 < s) (hc : 0 ≤ C)
    (hb : ∀ n : ℕ, |P.value (s+h*n)-Q.value (s+h*n)| ≤ C*Real.exp (-h*T)^n)
    (hx : x < T) :
    ∃ H : ℝ, ∃ hH : 0 < H, ∀ g : Test,
      (∀ z : I, z.val ≤ Real.exp (-H*x) → g z = 0) →
        P.action hs hH g = Q.action hs hH g := by
  obtain ⟨k,hk,hq⟩ := stride hh hx
  refine ⟨_,hk,action_local hs hk hc (T:=T) ?_ hq⟩
  intro n
  have h1 : h*(k*n:ℕ) = h*k*n := by push_cast; ring
  have h2 : Real.exp (-h*T)^(k*n) = Real.exp (-(h*k)*T)^n := by
    rw [pow_mul,←Real.exp_nat_mul]
    congr 2
    ring
  simpa only [h1,h2] using hb (k*n)

end Mixture


end MMSE
