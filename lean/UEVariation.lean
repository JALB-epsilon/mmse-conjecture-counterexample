import UEMatch
import UDGuard

/-! # Variation estimate for bounded clouds on possibly different supports -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.Cloud

variable {P Q : Cloud} {s : ℂ} {L d : ℝ}

private lemma risk_difference (hP : P.Guarded L s) (hQ : Q.Guarded L s) (y : ℝ) :
    P.R s y - Q.R s y = ∑ u ∈ P.S ∪ Q.S, ((P.w u-Q.w u:ℝ):ℂ) *
      (ek s y u * ((u:ℂ)-P.m s y) * ((u:ℂ)-Q.m s y)) := by
  rw [variation_sum,hP.cross y (Q.m s y),hQ.cross y (P.m s y)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma risk_bound (hP : P.Guarded L s) (hQ : Q.Guarded L s)
    (hd : 0 ≤ d) (h₁ : ∀ u ∈ P.S, |u| ≤ d) (h₂ : ∀ u ∈ Q.S, |u| ≤ d) (y : ℝ) :
    ‖P.R s y - Q.R s y‖ ≤ ∑ u ∈ P.S ∪ Q.S,
      (d+L*d)^2 * |P.w u-Q.w u| * gk s.re y u := by
  rw [risk_difference hP hQ]
  apply norm_sum_le_of_le
  intro u hu
  have hub : ‖(u:ℂ)‖ ≤ d := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Finset.mem_union.mp hu).elim (h₁ u) (h₂ u)
  have hm := (norm_sub_le (u:ℂ) (P.m s y)).trans (add_le_add hub (hP.m_support hd h₁ y))
  have hm' := (norm_sub_le (u:ℂ) (Q.m s y)).trans (add_le_add hub (hQ.m_support hd h₂ y))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_mul,ek_norm,mul_assoc (gk _ _ _)]
  have h : ‖(u:ℂ)-P.m s y‖ * ‖(u:ℂ)-Q.m s y‖ ≤ (d+L*d)^2 := by
    rw [pow_two]
    exact mul_le_mul hm hm' (norm_nonneg _) ((norm_nonneg _).trans hm)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (gk_pos _ _ _).le)
    (abs_nonneg _)).trans_eq ?_
  ring

theorem Guarded.B_variation (hP : P.Guarded L s) (hQ : Q.Guarded L s)
    (hs : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re) (hd : 0 ≤ d)
    (h₁ : ∀ u ∈ P.S, |u| ≤ d) (h₂ : ∀ u ∈ Q.S, |u| ≤ d) :
    ‖P.B s - Q.B s‖ ≤ 2 * ‖s‖ * (d+L*d)^2 * P.variation Q := by
  have hi (u : ℝ) (_ : u ∈ P.S ∪ Q.S) :
      Integrable (fun y => (d+L*d)^2 * |P.w u-Q.w u| * gk s.re y u) :=
    (gk_integrable hs u).const_mul _
  have h := norm_integral_le_of_norm_le (integrable_finset_sum _ hi)
    (ae_of_all _ (risk_bound hP hQ hd h₁ h₂))
  rw [integral_finset_sum _ hi] at h
  simp_rw [integral_const_mul,gk_integral hs] at h
  rw [← Finset.sum_mul,← Finset.mul_sum] at h
  rw [B,B,← mul_sub,← integral_sub (hP.R_integrable hs) (hQ.R_integrable hs),norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  have hs' := Real.sqrt_pos.mpr hs
  have ht : √‖s‖ ≤ 2 * √s.re := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [Real.sq_sqrt hs.le]⟩
  rw [prefactor_norm]
  unfold variation
  calc
    _ = √‖s‖ / √s.re * ‖s‖ * (d+L*d)^2 * ∑ u ∈ P.S ∪ Q.S, |P.w u-Q.w u| := by
      field_simp
    _ ≤ _ := by gcongr; exact (div_le_iff₀ hs').mpr ht

end MMSE.Inverse.Cloud
