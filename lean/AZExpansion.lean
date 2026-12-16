import AZPowers

/-! # Joint six-level projection and the limiting coefficients -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design

variable {f : ℝ → ℝ} {c : ℕ → ℝ} {t : Six}

def short (c : ℕ → ℝ) (s : ℝ) := ∑ n ∈ Finset.range 7, c n * s^n

lemma truncate (h : Expansion f c) :
    Tendsto (fun s : ℝ => (f s - short c s)/s^6) (𝓝[>] 0) (𝓝 0) := by
  unfold Expansion at h
  have h' := (h.add_const (c 7)).mul down
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsp : 0 < s := hs
  rw [Design.polynomial,Finset.sum_range_succ,short]
  field_simp
  ring

lemma rescaled (ht : t ∈ allowed) (h1 : c 1 = 0) (j : Fin 6) (s : ℝ) :
    ∑ i, row j t i * short c (t i * s) = c (degree j) * s^degree j := by
  rw [← polynomial ht (fun n => c n*s^n) (by simp only [h1,zero_mul]) j]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl ?_)
  intro n _
  rw [mul_pow]
  ring

lemma project (h : Expansion f c) (ht : t ∈ allowed)
    (h1 : c 1 = 0) (j : Fin 6) :
    Tendsto (fun s : ℝ => (∑ i, row j t i * f (t i*s)) / s^degree j)
      (𝓝[>] 0) (𝓝 (c (degree j))) := by
  have h := truncate h
  have hh (i : Fin 6) :
      Tendsto (fun s : ℝ => row j t i * (f (t i*s) - short c (t i*s)) / s^degree j)
        (𝓝[>] 0) (𝓝 0) := by
    have hh := ((h.comp (down_mul (ht.1 i))).const_mul (row j t i * t i^6)).mul
      (down.pow (6-degree j))
    rw [mul_zero, zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hp : 0 < t i := ht.1 i
    have he : s^6 = s^(6-degree j) * s^degree j := by
      rw [← pow_add,Nat.sub_add_cancel (degree_le _)]
    rw [Function.comp_apply,mul_pow,he]
    field_simp
  have H := (tendsto_finset_sum Finset.univ (fun i _ => hh i)).add_const (c (degree j))
  rw [Finset.sum_const_zero,zero_add] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  simp only [← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,rescaled ht h1]
  field_simp
  ring_nf
  simp only [mul_comm s]



end Sharp

end Three

end MMSE
