import ADSystem

/-! # The base point of the seven sample equations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open Witness

structure Contact (x : Point) : Prop where
  mem : x ∈ box
  zero : ∀ i, correction vars i x = 0

lemma contact : ∃ x, Contact x := by
  obtain ⟨x,hx,h⟩ := fixed
  exact ⟨x,hx,h⟩

lemma raw_difference (x : Point) (n : ℕ) :
    Table.difference vars n x = weight n * raw (base x) n := by
  apply Complex.ofReal_injective
  rw [evaluate_difference,raw_base,(left x).term_complex,(right x).term_complex]
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub,mul_sub]

namespace Contact

variable {x : Point} (h : Contact x)

include h

lemma a : 0 < x 0 := by
  have hp : (1:ℝ)/4 ≤ point 0 := by
    rw [point,div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr D_pos),one_mul]
    exact_mod_cast (by decide +kernel : (D:ℤ) ≤ V 0 * 4)
  have hr : Witness.radius < (1:ℝ)/4 := by
    rw [Witness.radius,← one_div,div_lt_div_iff₀ (Nat.cast_pos.mpr R_pos) (by norm_num),one_mul,one_mul]
    exact_mod_cast (by decide +kernel : 4 < R)
  have hv := (norm_le_pi_norm (x-point) 0).trans (norm_point h.mem)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hv
  linarith only [hp,hv.1,hr]

lemma b : 0 < (first (base x)).b := positive h.mem point_positive.1

lemma d : 0 < (second (base x)).b := positive h.mem point_positive.2

lemma interior : box ∈ 𝓝 x := by
  have he : step x = x := by ext i; simp only [step,h.zero,zero_div,sub_zero]
  have hh := (norm_sub_le_norm_sub_add_norm_sub (step x) (step point) point).trans
    (add_le_add (step_lipschitz h.mem point_mem) step_initial)
  rw [he] at hh
  apply Metric.closedBall_mem_nhds_of_mem
  rw [Metric.mem_ball,dist_eq_norm]
  linarith only [hh,norm_point h.mem,radius_pos]

lemma vanishing (n : ℕ) (hn : n < 8) : Table.difference vars n x = 0 := by
  rcases lt_or_ge n 3 with hk|hk
  · exact congrFun (Table.early vars hk) x
  let j : Fin 5 := ⟨n-3,by omega⟩
  have he := mix_kernel _ (fun i => (apply_correction x i).symm.trans (h.zero i)) j
  rw [zsmul_eq_mul,show j.val+3 = n by dsimp [j]; omega] at he
  exact (mul_eq_zero.mp he).resolve_left (multiplied_ne j)

lemma low (n : ℕ) (hn : n < 8) : raw (base x) n = 0 := by
  have hh := h.vanishing n hn
  rw [raw_difference] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_pos.mpr (weight_pos n)).ne'

lemma enhanced (n : ℕ) (hn : n < 8) : coeff (base x) n = 0 := by
  cases n with
  | zero => exact h.low 0 hn
  | succ n =>
    rw [coeff,enhance,h.low _ hn,h.low n (by omega),mul_zero,add_zero]

lemma measured {p q : Triple ℝ} (hp : p = first (base x)) (hq : q = second (base x))
    (X : Spectrum p) (Y : Spectrum q) :
    ∃ s : ℝ, 0 < s ∧ mmse X.law s ≠ mmse Y.law s := by
  rw [base_first] at hp
  rw [base_second] at hq
  subst p q
  let c := Table.difference vars 8 x / weight 8
  have hc : c < -138 := (right_eight h.mem).2
  have ht : Tendsto (fun s => (mmse X.law s - mmse Y.law s)/s^8) (𝓝[>] 0) (𝓝 c) := by
    apply X.measured Y
    · intro i hi
      rw [← sub_eq_zero,← evaluate_difference,h.vanishing i hi,Complex.ofReal_zero]
    have hn : (weight 8:ℂ) ≠ 0 := by exact_mod_cast (weight_pos 8).ne'
    rw [← evaluate_difference,show c = _ from rfl,Complex.ofReal_div,Complex.ofReal_natCast,
      mul_div_cancel₀ _ hn]
  obtain ⟨s,hs,hn⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0).and
    (ht.eventually_ne (show c ≠ 0 by linarith only [hc]))).exists
  exact ⟨s,hs,fun he => hn (by rw [he,sub_self,zero_div])⟩

end Contact

end Design

end Three

end MMSE
