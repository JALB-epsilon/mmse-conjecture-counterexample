import AThree

/-! # The single-law polynomial through degree eight -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


open Low Low.Primitive Jets

def Triple.realScaled (p : Triple ℝ) : Triple ℝ :=
  ⟨(D:ℝ)*p.a,(D:ℝ)^2*p.b,(D:ℝ)*p.c⟩

def Triple.term (p : Triple ℝ) (n : ℕ) :=
  Table.integrated p.realScaled n / weight n

def Triple.poly (p : Triple ℝ) (s : ℝ) := ∑ n ∈ Finset.range 9, p.term n * s^n
def Triple.cpoly (p : Triple ℝ) (s : ℂ) := ∑ n ∈ Finset.range 9, (p.term n:ℂ)*s^n

namespace Triple

variable (p : Triple ℝ)

lemma term_complex (n : ℕ) : Table.integrated p.scaled n = (weight n:ℂ)*p.term n := by
  have he : Table.Compatible (fun (x : ℝ) (y : ℂ) => (x:ℂ) = y) := by
    constructor
    · simp
    · simp
    · intro _ _ _ _ h k; simp [h,k]
    · intro _ _ _ _ h k; simp [h,k]
    · intro _ _ _ _ h k; simp [h,k]
    intro a _ _ h
    simp [zsmul_eq_mul,h]
  have hh := he.map_integrated (p:=p.realScaled) (q:=p.scaled)
    (by simp [Table.Compatible.triple,realScaled,scaled]) n
  have hp : (weight n:ℂ) ≠ 0 := by exact_mod_cast (weight_pos n).ne'
  rw [term,Complex.ofReal_div,Complex.ofReal_natCast,mul_div_cancel₀ _ hp,hh]

lemma first_terms :
    p.term 0 = 1 ∧ p.term 1 = -1 ∧ p.term 2 = 1-p.a^2/2 := by
  have h : (D:ℝ) ≠ 0 := by exact_mod_cast D_pos.ne'
  obtain ⟨h0,h1,h2⟩ := Table.first_three p.realScaled
  simp only [term,h0,h1,h2]
  refine ⟨?_,?_,?_⟩ <;> norm_num [realScaled,weight,D_pos.ne']
  all_goals try field_simp
  ring

lemma poly_real (s : ℝ) : p.cpoly s = (p.poly s:ℂ) := by
  simp [cpoly,poly]

lemma poly_continuous : Continuous p.poly := by unfold poly; fun_prop

lemma poly_analytic : Analytic (fun s _ => p.cpoly s) := by
  unfold Analytic Function.uncurry cpoly
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_fst.pow i)

lemma poly_mixed {k : ℕ} (hk : k ≤ 8) (l : ℕ) :
    mixed (fun s _ => p.cpoly s) k l =
      if l = 0 then (-2:ℂ)^k * (p.term k : ℂ) * k.factorial else 0 := by
  have hj (i : ℕ) : AnalyticAt ℂ (fun s => (p.term i:ℂ)*s^i) 0 :=
    analyticAt_const.mul (analyticAt_id.pow i)
  have h : iteratedDeriv k p.cpoly 0 = (p.term k:ℂ)*k.factorial := by
    unfold cpoly
    rw [iteratedDeriv_fun_sum (fun i _ => (hj i).contDiffAt)]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
    · rw [iteratedDeriv_const_mul _ (analyticAt_id.pow k).contDiffAt,
        iteratedDeriv_fun_pow_zero,if_pos rfl]
    intro i _ hne
    rw [iteratedDeriv_const_mul _ (analyticAt_id.pow i).contDiffAt,
      iteratedDeriv_fun_pow_zero,if_neg hne.symm,Nat.cast_zero,mul_zero]
  change (-2:ℂ)^k * iteratedDeriv l (fun _ : ℂ => iteratedDeriv k p.cpoly 0) 0 = _
  rw [h,iteratedDeriv_const]
  split <;> ring

end Triple


end Three

end MMSE
