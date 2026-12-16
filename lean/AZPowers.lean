import AZCoords
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smooth interpolation at six distinct positive levels -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

abbrev Six := Fin 6 → ℝ

def degree (j : Fin 6) : ℕ := if j = 0 then 0 else j.val + 1

lemma degree_of_ne {j : Fin 6} (hj : j ≠ 0) : degree j = j.val + 1 := if_neg hj

lemma degree_le (j : Fin 6) : degree j ≤ 6 := by unfold degree; split <;> omega

lemma degree_ne (j : Fin 6) : degree j ≠ 1 := by unfold degree; split <;> omega

def powers (t : Six) : Six →ₗ[ℝ] Six where
  toFun w j := ∑ i, w i * (t i)^degree j
  map_add' u v := by ext i; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c u := by ext i; simp [mul_assoc,Finset.mul_sum]

variable {t w : Six}

lemma exists_degree {n : ℕ} (hn : n ≤ 6) (hx : n ≠ 1) : ∃ j, degree j = n := by
  by_cases hz : n = 0
  · exact ⟨0,hz.symm⟩
  let j : Fin 6 := ⟨n-1,by omega⟩
  refine ⟨j,?_⟩
  have hne : j ≠ 0 := by simp [j]; omega
  rw [degree_of_ne hne]
  dsimp [j]
  omega

lemma moment_zero (h : powers t w = 0) (n : ℕ) (hn : n ≤ 6) (hx : n ≠ 1) :
    ∑ i, w i * (t i)^n = 0 := by
  obtain ⟨j,hj⟩ := exists_degree hn hx
  rw [← hj]
  exact congrFun h j

lemma weighted_product (h : powers t w = 0) (I : Finset (Fin 6)) (n : ℕ)
    (hn : n+I.card ≤ 6) :
    ∑ i, w i * (t i)^n * ∏ j ∈ I, (1 - (t j)⁻¹*t i) =
    (if n = 0 then -(∑ j ∈ I, (t j)⁻¹) * (∑ i, w i*t i)
      else if n = 1 then ∑ i, w i*t i else 0) := by
  induction I using Finset.induction_on generalizing n with
  | empty =>
    by_cases h1 : n = 1
    · simp [h1]
    simp only [Finset.prod_empty,mul_one]
    rw [moment_zero h n (by simp at hn; exact hn) h1]
    simp [h1]
  | @insert j I hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hn
    have h₀ := ih n (by omega)
    have h₁ := ih (n+1) (by omega)
    simp only [Finset.prod_insert hj]
    have he (i : Fin 6) : w i * t i ^ n * ((1-(t j)⁻¹*t i) * ∏ k ∈ I, (1-(t k)⁻¹*t i)) =
        w i * t i ^ n * (∏ k ∈ I, (1-(t k)⁻¹*t i)) -
          (t j)⁻¹ * (w i*t i^(n+1)*(∏ k ∈ I, (1-(t k)⁻¹*t i))) := by
      rw [pow_succ]
      ring
    simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [h₀,h₁,Finset.sum_insert hj]
    by_cases hn₀ : n = 0
    · simp [hn₀]
      ring
    simp [hn₀]

lemma powers_injective (ht : ∀ i, 0 < t i) (hi : Function.Injective t) :
    Function.Injective (powers t) := by
  apply (injective_iff_map_eq_zero _).2
  intro w hw
  have h := weighted_product hw Finset.univ 0 (by simp)
  have hz (i : Fin 6) : ∏ j, (1 - (t j)⁻¹ * t i) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [inv_mul_cancel₀ (ht i).ne',sub_self]
  simp only [hz,mul_zero,Finset.sum_const_zero,if_true] at h
  have hp : 0 < ∑ j, (t j)⁻¹ := Finset.sum_pos
    (fun j _ => inv_pos.mpr (ht j)) Finset.univ_nonempty
  have h₁ := (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr hp.ne')
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi (fun i => ?_)
  by_cases h' : i.val = 1
  · simpa only [h',pow_one] using h₁
  exact moment_zero hw _ (by omega) h'



def allowed : Set Six := {u | (∀ i, 0 < u i) ∧ Function.Injective u}

lemma allowed_open : IsOpen allowed := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  have hp : ∀ᶠ v : Six in 𝓝 u, ∀ i, 0 < v i := by
    refine eventually_all.mpr fun i => ?_
    exact (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hu.1 i))
  have hi : ∀ᶠ v : Six in 𝓝 u, Function.Injective v := by
    simp only [Function.Injective,eventually_all]
    intro i j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hn : u i - u j ≠ 0 := sub_ne_zero.mpr (hu.2.ne h)
    filter_upwards [((continuous_apply i).sub (continuous_apply j)).continuousAt.eventually_ne hn]
      with v hv hh
    exact (hv (sub_eq_zero.mpr hh)).elim
  exact hp.and hi

def op (u : Six) := (powers u).toContinuousLinearMap
def row (j : Fin 6) (u : Six) := (op u).inverse (Pi.single j 1)
def iso (h : t ∈ allowed) : Six ≃L[ℝ] Six :=
  (LinearEquiv.ofInjectiveEndo _ (powers_injective h.1 h.2)).toContinuousLinearEquiv

lemma row_eq (h : t ∈ allowed) (j : Fin 6) : row j t = (iso h).symm (Pi.single j 1) := by
  rw [row,show op t = (iso h).toContinuousLinearMap from rfl,ContinuousLinearMap.inverse_equiv]
  rfl

open scoped ContDiff

lemma op_smooth : ContDiff ℝ ∞ op := by
  refine contDiff_clm_apply_iff.mpr fun v => contDiff_pi.mpr fun j => ?_
  change ContDiff ℝ ∞ (fun t : Six => ∑ i, v i*(t i)^degree j)
  fun_prop

lemma row_smooth (j i : Fin 6) : ContDiffOn ℝ ∞ (fun u => row j u i) allowed := by
  intro t ht
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (op t) := contDiffAt_map_inverse (iso ht)
  have h : ContDiffAt ℝ ∞ (row j) t :=
    (hi.comp t op_smooth.contDiffAt).clm_apply contDiffAt_const
  exact (contDiffAt_pi.mp h i).contDiffWithinAt

lemma dual (h : t ∈ allowed) (j k : Fin 6) :
    ∑ i, row j t i * (t i)^degree k = if k = j then 1 else 0 := by
  rw [row_eq h]
  change iso h ((iso h).symm (Pi.single j 1)) k = _
  rw [ContinuousLinearEquiv.apply_symm_apply,Pi.single_apply]

lemma separate (h : t ∈ allowed) (y : Six) (hy : ∀ j, ∑ i, row j t i * y i = 0)
    (i : Fin 6) : y i = 0 := by
  let e := iso h
  let w (j : Fin 6) := e.symm (Pi.single j 1)
  simp only [row_eq h] at hy
  change ∀ j, ∑ k, w j k*y k = 0 at hy
  let v : Six := Pi.single i 1
  have he : v = ∑ j, (e v j) • w j := by
    apply e.injective
    rw [map_sum]
    simp only [w,map_smul,e.apply_symm_apply]
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  have h' : ∑ k, v k*y k = 0 := by
    rw [he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hy,mul_zero,Finset.sum_const_zero]
  simpa [v,Pi.single_apply] using h'

lemma degree_injective : Function.Injective degree := by
  intro i j h
  unfold degree at h
  split_ifs at h <;> omega

lemma polynomial (ht : t ∈ allowed) (c : ℕ → ℝ) (h : c 1 = 0) (j : Fin 6) :
    ∑ i, row j t i * (∑ n ∈ Finset.range 7, c n * (t i)^n) = c (degree j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem (degree j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (degree_le j)))]
  · simp_rw [mul_left_comm (row j t _) (c _)]
    rw [← Finset.mul_sum,dual ht,if_pos rfl,mul_one]
  intro n hn hne
  by_cases h1 : n = 1
  · simp [h1,h]
  obtain ⟨k,hk⟩ := exists_degree (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) h1
  have hk' : k ≠ j := fun he => hne (hk.symm.trans (congrArg degree he))
  simp_rw [← hk,mul_left_comm (row j t _) (c _)]
  rw [← Finset.mul_sum,dual ht,if_neg hk',mul_zero]

end Sharp

end Three

end MMSE
