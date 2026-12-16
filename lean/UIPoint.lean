import UISeed
import UDRisk
import UEVariation
import UDAnalytic

/-! # Sector bounds for the first variation and the high-signal tails -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}


variable {β K c₀ η : ℝ}

lemma paired_decay {z₁ z₂ : ℂ} (hp : P.Controlled a) (hq : Q.Controlled a)
    (h : ‖z₁‖ ≤ 10^10 * a^4 * Real.exp x * P.total)
    (k : ‖z₂‖ ≤ 10^10 * a^4 * Real.exp x * Q.total) :
    ‖z₁-z₂‖ ≤ 4 * 10^10 * a^4 * Real.exp x := by
  refine (norm_sub_le ..).trans ((add_le_add h k).trans ?_)
  rw [← mul_add]
  have h' : P.total + Q.total ≤ 4 := by linarith only [hp.total_le,hq.total_le]
  exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq (by ring)

lemma cubic_exp (hu : 0 < u) : u^3 * Real.exp (-u/128) ≤ 384^3 := by
  have h : u ≤ 384 * Real.exp (u/384) := by linarith only [Real.add_one_le_exp (u/384)]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le h 3) (Real.exp_pos _).le) ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  norm_num [show 3*(u/384)+ -u/128 = 0 by ring]

lemma two_estimates (hu : 0 < u) (hx : 0 ≤ x) (hβ : 0 < β)
    (hk : 0 ≤ K) (hc : 0 ≤ c₀) (he : 0 ≤ η)
    (h₁ : c₀ * η ≤ β) (h₂ : c₀*K*384^3*η ≤ β^2)
    (hx₁ : x ≤ c₀ * u * η) (hx₂ : x ≤ K * Real.exp (-u/128)) :
    x ≤ β * min u u⁻¹ := by
  rw [mul_min_of_nonneg _ _ hβ.le]
  refine le_min (hx₁.trans ?_) ((le_mul_inv_iff₀ hu).mpr ?_)
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ hu.le
  apply (sq_le_sq₀ (mul_nonneg hx hu.le) hβ.le).mp
  calc
    (x*u)^2 = x*x*u^2 := by ring
    _ ≤ (c₀*u*η)*(K*Real.exp (-u/128))*u^2 := by gcongr
    _ = c₀*K*(u^3*Real.exp (-u/128))*η := by ring
    _ ≤ c₀*K*384^3*η := by gcongr; exact cubic_exp hu
    _ ≤ _ := h₂

lemma sector_positive {s : ℂ} (hs : Sector a s) : 0 < ‖s‖ :=
  hs.pos.trans_le (Complex.re_le_norm _)

theorem seed_pointwise (m : ℕ) (ha : 16 ≤ a) (hd : 1 ≤ d) (hb : 0 < β) :
    ∃ η > 0, ∀ P Q : Cloud, P.Controlled a → Q.Controlled a →
      P.Spaced 1 → Q.Spaced 1 → P.Matched Q 0 d m → P.variation Q ≤ η →
      ∀ s, Sector a s → ‖P.B s - Q.B s‖ ≤ β * min ‖s‖ ‖s‖⁻¹ := by
  let C := 2*(d+2*a*d)^2
  let D := 4*10^10*a^4
  have ha' : 0 < a := by linarith
  have hd' : 0 < d := by linarith
  have hc : 0 < C := by unfold C; positivity
  have hk : 0 < D := by unfold D; positivity
  refine ⟨min (β/C) (β^2/(C*D*384^3)),by positivity,?_⟩
  intro P Q hp hq hps hqs hm he s hs
  have h1 := (le_div_iff₀ hc).mp (he.trans (min_le_left _ _))
  have h2 := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right _ _))
  rw [mul_comm] at h1 h2
  refine two_estimates (sector_positive hs) (norm_nonneg _) hb hk.le hc.le
    (P.variation_nonneg Q) h1 h2 ?_ ?_
  · have h := (hp.guarded hs).B_variation (hq.guarded hs) hs.pos hs.norm_le hd'.le
      (by simpa only [sub_zero] using hm.left) (by simpa only [sub_zero] using hm.right)
    exact h.trans_eq (by unfold C; ring)
  have h := paired_decay hp hq (hp.B_spacing hs zero_le_one hps)
    (hq.B_spacing hs zero_le_one hqs)
  simpa only [one_pow,mul_one] using h



lemma seed_estimate (m : ℕ) (conv : SectorConversion Small) : SeedEstimate m := by
  filter_upwards [conv,eventually_ge_atTop (16:ℝ)] with a ha h₀ d hd b hb
  let β := b / Real.exp (3*a)
  have hp : 0 < β := by unfold β; positivity
  obtain ⟨η,hη,h⟩ := seed_pointwise m h₀ hd hp
  refine ⟨η,hη,?_⟩
  intro P Q _ hP hQ hs ht hm hv
  have hh := ha (P.B - Q.B) (P.profile - Q.profile) β hp.le
    (fun _ hu => (hP.B_analytic hu).sub (hQ.B_analytic hu))
    (fun x => by simp only [Pi.sub_apply,Complex.ofReal_exp,Cloud.B_exp,Complex.ofReal_sub])
    (h P Q hP hQ hs ht hm hv)
  exact hh.mono (div_mul_cancel₀ b (Real.exp_pos (3*a)).ne').le


end Placement

end Inverse

end MMSE
