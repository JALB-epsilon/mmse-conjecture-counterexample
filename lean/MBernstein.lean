import MBase
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! # Geometric moment bounds localize a linear functional -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval

abbrev Test := C(I,ℝ)
abbrev Action := Test →L[ℝ] ℝ
def coord : Test := ⟨fun z => z.val,continuous_subtype_val⟩
variable {F : Action} {g : Test} {R C q : ℝ} {n j k : ℕ}

lemma difference_bound (hF : ∀ n : ℕ, |F (coord^n)| ≤ C*R^n) (k j : ℕ) :
    |F (coord^k*(1-coord)^j)| ≤ C*R^k*(1+R)^j := by
  induction j generalizing k with
  | zero => simpa using hF k
  | succ j ih =>
    rw [show coord^k*(1-coord)^(j+1) =
        coord^k*(1-coord)^j - coord^(k+1)*(1-coord)^j by ring,map_sub]
    exact (abs_sub _ _).trans ((add_le_add (ih k) (ih (k+1))).trans_eq (by ring))

lemma bern_bound (hF : ∀ n : ℕ, |F (coord^n)| ≤ C*R^n) (n k : ℕ) :
    |F (bernstein n k)| ≤ C*(R^k*(1+R)^(n-k)*(n.choose k:ℝ)) := by
  have he : bernstein n k = (n.choose k:ℝ) • (coord^k*(1-coord)^(n-k)) := by
    ext x
    simp [coord,bernstein_apply,mul_assoc]
  rw [he,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (difference_bound hF k (n-k))
    (Nat.cast_nonneg _)).trans_eq (by ring)

lemma coefficient (hR : 0 ≤ R) (hc : 0 ≤ C) (hF : ∀ n : ℕ, |F (coord^n)| ≤ C*R^n)
    (hg : ∀ x : I, x.val ≤ q → g x = 0) (hn : 0 < n) (k : Fin (n+1)) :
    |g (bernstein.z k)*F (bernstein n k)| ≤
    (‖g‖*C*Real.exp (-q)^n)*((Real.exp 1*R)^k.val*(1+R)^(n-k.val)*(n.choose k.val:ℝ)) := by
  by_cases h : (bernstein.z k).val ≤ q
  · rw [hg _ h,zero_mul,abs_zero]
    positivity
  have h0 : 1 ≤ Real.exp (-q)^n*Real.exp 1^k.val := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,Real.one_le_exp_iff]
    change ¬(k.val:ℝ)/n ≤ q at h
    have h1 := (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp (lt_of_not_ge h)
    linarith
  have h2 : |g (bernstein.z k)| ≤ ‖g‖ := by
    rw [←Real.norm_eq_abs]
    exact g.norm_coe_le_norm _
  rw [abs_mul]
  refine (mul_le_mul h2 (bern_bound hF n k) (abs_nonneg _) (norm_nonneg _)).trans ?_
  refine (le_mul_of_one_le_right (by positivity) h0).trans_eq ?_
  rw [mul_pow]
  ring

lemma bern_estimate (hR : 0 ≤ R) (hc : 0 ≤ C) (hF : ∀ n : ℕ, |F (coord^n)| ≤ C*R^n)
    (hg : ∀ x : I, x.val ≤ q → g x = 0) (hn : 0 < n) :
    |F (bernsteinApproximation n g)| ≤ ‖g‖*C*(Real.exp (-q)*(Real.exp 1*R+(1+R)))^n := by
  have he : bernsteinApproximation n g =
      ∑ k : Fin (n+1), g (bernstein.z k) • bernstein n k.val := by
    ext x
    simp [bernsteinApproximation.apply,ContinuousMap.sum_apply,smul_eq_mul,mul_comm]
  rw [he,map_sum,mul_pow,←mul_assoc,add_pow,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  simp only [map_smul,smul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun k _ => coefficient hR hc hF hg hn k))

theorem local_zero (hR : 0 ≤ R) (hc : 0 ≤ C)
    (hF : ∀ n : ℕ, |F (coord^n)| ≤ C*R^n)
    (hq : (Real.exp 1+1)*R < q) (hg : ∀ x : I, x.val ≤ q → g x = 0) : F g = 0 := by
  have hb : Real.exp (-q)*(Real.exp 1*R+(1+R)) < 1 := by
    rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp q]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).const_mul (‖g‖*C)
  rw [mul_zero] at hlim
  have hz := squeeze_zero' (f:=fun n => |F (bernsteinApproximation n g)|)
    (Eventually.of_forall (fun _ => abs_nonneg _))
    ((eventually_gt_atTop 0).mono (fun _ hn => bern_estimate hR hc hF hg hn)) hlim
  exact abs_eq_zero.mp (tendsto_nhds_unique
    ((F.continuous.tendsto g).comp (bernsteinApproximation_uniform g)).abs hz)


end MMSE
