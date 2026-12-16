import ADPowers
import ACExpansion

/-! # Projection of the small-signal responses onto the seven free coefficients -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

def polynomial (c : ℕ → ℝ) (s : ℝ) := ∑ i ∈ Finset.range 8, c i * s^i

def Expansion (f : ℝ → ℝ) (c : ℕ → ℝ) :=
  Tendsto (fun s : ℝ => (f s - polynomial c s)/s^7) (𝓝[>] 0) (𝓝 0)

def enhance (c : ℕ → ℝ) (B : ℝ) : ℕ → ℝ
  | 0 => c 0
  | n+1 => c (n+1) + B*c n

variable {f g : ℝ → ℝ} {c d : ℕ → ℝ} {a : ℝ} {t : Vec}

lemma down : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

lemma down_mul (ha : 0 < a) :
    Tendsto (fun s : ℝ => a*s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using down.const_mul a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact mul_pos ha hs

lemma down_sq : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using down.pow 2,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact pow_pos (show 0 < s from hs) _

lemma expansion_law {p : Triple ℝ} (A : Spectrum p) : Expansion (mmse A.law) p.term := by
  have h := (A.expansion.add_const (p.term 8)).mul down
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' := (show 0 < s from hs).ne'
  rw [Triple.poly,Finset.sum_range_succ,polynomial]
  field_simp
  ring

lemma Expansion.scale (h : Expansion f c) (ha : 0 < a) :
    Expansion (fun s => a*f (a*s)) (fun n => a^(n+1)*c n) := by
  have h₀ := (show Tendsto _ _ _ from h).comp (down_mul ha)
  have ht := h₀.const_mul (a^8)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have he : polynomial (fun n => a^(n+1)*c n) s = a*polynomial c (a*s) := by
    rw [polynomial,polynomial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow,pow_succ]
    ring
  rw [he,Function.comp_apply]
  field_simp

lemma Expansion.sub (h : Expansion f c) (h' : Expansion g d) :
    Expansion (fun s => f s-g s) (fun n => c n-d n) := by
  unfold Expansion at *
  have ht := h.sub h'
  rw [sub_zero] at ht
  refine ht.congr (fun s => ?_)
  simp only [polynomial,sub_mul,Finset.sum_sub_distrib]
  ring

lemma enhance_polynomial (c : ℕ → ℝ) (B s : ℝ) :
    polynomial (enhance c B) s = (1+B*s)*polynomial c s - B*c 7*s^8 := by
  have he : polynomial (enhance c B) s =
      polynomial c s + B*s*∑ i ∈ Finset.range 7, c i*s^i := by
    rw [polynomial,polynomial,Finset.sum_range_succ',Finset.sum_range_succ' (fun i => c i*s^i) 7]
    simp only [enhance,add_mul,Finset.sum_add_distrib]
    have ht : ∑ i ∈ Finset.range 7, B*c i*s^(i+1) =
        B*s*∑ i ∈ Finset.range 7, c i*s^i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)
    rw [ht]
    ring
  rw [he,polynomial,Finset.sum_range_succ]
  ring

lemma Expansion.enhance (h : Expansion f c) (B : ℝ) :
    Expansion (fun s => (1+B*s)*f s) (Design.enhance c B) := by
  unfold Expansion at *
  have ht := (((down.const_mul B).const_add 1).mul h).add (down.const_mul (B*c 7))
  rw [mul_zero,mul_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' := (show 0 < s from hs).ne'
  rw [enhance_polynomial]
  field_simp
  ring



lemma Projector.rescaled (P : Projector t) (h1 : c 1 = 0) (j : Fin 7) (s : ℝ) :
    ∑ i, P.row j i * Design.polynomial c (t i * s) = c (degree j) * s^degree j := by
  rw [← P.polynomial (fun n => c n*s^n) (by simp only [h1,zero_mul]) j]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl ?_)
  intro n _
  rw [mul_pow]
  ring

lemma Expansion.project (h : Expansion f c) (ht : ∀ i, 0 < t i) (P : Projector t)
    (h1 : c 1 = 0) (j : Fin 7) :
    Tendsto (fun s : ℝ => (∑ i, P.row j i * f (t i*s)) / s^degree j)
      (𝓝[>] 0) (𝓝 (c (degree j))) := by
  unfold Expansion at h
  have hh (i : Fin 7) :
      Tendsto (fun s : ℝ => P.row j i * (f (t i*s) - polynomial c (t i*s)) / s^degree j)
        (𝓝[>] 0) (𝓝 0) := by
    have hh := ((h.comp (down_mul (ht i))).const_mul (P.row j i * t i^7)).mul
      (down.pow (7-degree j))
    rw [mul_zero, zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hp : 0 < t i := ht i
    have he : s^7 = s^(7-degree j) * s^degree j := by
      rw [← pow_add,Nat.sub_add_cancel (degree_le _)]
    rw [Function.comp_apply,mul_pow,he]
    field_simp
  have H := (tendsto_finset_sum Finset.univ (fun i _ => hh i)).add_const (c (degree j))
  rw [Finset.sum_const_zero,zero_add] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  simp only [← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,P.rescaled h1]
  field_simp
  ring_nf
  simp only [mul_comm s]

end Design

end Three

end MMSE
