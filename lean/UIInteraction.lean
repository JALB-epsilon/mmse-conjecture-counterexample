import UIPoint
import UIRates
import UECancel

/-! # Sector estimates for separated groups -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace Placement

variable {P Q : Cloud} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → Cloud} {w t : Fin n → ℝ}


variable {H J : Option (Fin n) → Cloud} {ζ : ℂ}

/-- Holomorphic continuation of the difference of the two interaction errors. -/
def complexInteraction (H J : Option (Fin n) → Cloud) (z : ℂ) : ℂ :=
  ((combine H).B z - (combine J).B z) - ∑ i, ((H i).B z - (J i).B z)

lemma interaction_axis (H J : Option (Fin n) → Cloud) (x : ℝ) :
    complexInteraction H J ↑(Real.exp x) = ↑(interaction H J x) := by
  simp only [complexInteraction,interaction,Pi.sub_apply,Complex.ofReal_exp,Cloud.B_exp,
    Complex.ofReal_sub,Complex.ofReal_sum]

lemma interaction_analytic (hp : (combine H).Controlled a) (hq : (combine J).Controlled a)
    (hH : ∀ i, (H i).Controlled a) (hJ : ∀ i, (J i).Controlled a)
    (hz : Sector a ζ) : AnalyticAt ℂ (complexInteraction H J) ζ := by
  exact ((hp.B_analytic hz).sub (hq.B_analytic hz)).sub
    (Finset.analyticAt_fun_sum (f:=fun i z => (H i).B z - (J i).B z)
      Finset.univ (fun i _ => ((hH i).B_analytic hz).sub ((hJ i).B_analytic hz)))

lemma interaction_decay (hp : (combine H).Controlled a) (hq : (combine J).Controlled a)
    (hH : ∀ i, (H i).Controlled a) (hJ : ∀ i, (J i).Controlled a)
    (hs : Separate H (distance L)) (ht : Separate J (distance L))
    (hz : Sector a ζ) : ‖complexInteraction H J ζ‖ ≤
      4 * 10^10 * a^4 * Real.exp (-‖ζ‖ * distance L ^ 2 / 128) := by
  have hd : 0 ≤ distance L := (Real.exp_pos _).le
  have hh := hp.B_groups hz (combine_groups H) (fun i _ => hH i) hd
    (fun i _ j _ => hs i j)
  have hk := hq.B_groups hz (combine_groups J) (fun i _ => hJ i) hd
    (fun i _ j _ => ht i j)
  rw [complexInteraction,Finset.sum_sub_distrib,sub_sub_sub_comm]
  exact paired_decay hp hq hh hk

lemma interaction_bound (hL : 10^12 ≤ L) (hc : 8 * Cloud.cancellationCost ≤ L)
    (hm : 1000000 ≤ m)
    (hp : (combine H).Controlled (5000*L)) (hq : (combine J).Controlled (5000*L))
    (hH : ∀ i, (H i).Controlled (5000*L)) (hJ : ∀ i, (J i).Controlled (5000*L))
    (hs : Separate H (distance L)) (ht : Separate J (distance L))
    (hj : ∀ i, (H i).Matched (J i) (site L i) (radius L) m)
    (ζ : ℂ) (hz : Sector (5000*L) ζ) :
    ‖complexInteraction H J ζ‖ ≤ Real.exp (-20000*L) * min ‖ζ‖ ‖ζ‖⁻¹ := by
  have hu := sector_positive hz
  rcases le_total ‖ζ‖ (Real.exp (-L/3)) with hl|hl
  · have hd := (normalized_low hL hu hl).trans (Real.exp_le_one_iff.mpr (by linarith))
    refine (Cloud.cancellation_interaction hz hp hq (combine_groups H) (combine_groups J)
      (fun i _ => hH i) (fun i _ => hJ i) (c:=site L) (fun i _ => hj i) hd).trans ?_
    exact (mul_le_mul_of_nonneg_right (cost_le_exp hL hc) (by unfold radius; positivity)).trans
      (small_signal hL hm hu hl)
  refine (interaction_decay hp hq hH hJ hs ht hz).trans ?_
  exact (mul_le_mul_of_nonneg_right (cost_le_exp hL (by linarith only [hL]))
    (Real.exp_pos _).le).trans (large_signal hL hu hl)

lemma interaction_estimate (hm : 1000000 ≤ m) (conv : SectorConversion Small) :
    InteractionEstimate m := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 conv
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (10^12:ℝ),
    eventually_ge_atTop (8 * Cloud.cancellationCost)] with L ht hL hc n H J _ hp hq hH hJ hs hv hj
  have he := hT (5000*L) (by linarith) (complexInteraction H J) (interaction H J)
    (Real.exp (-20000*L)) (Real.exp_pos _).le
    (fun _ hz => interaction_analytic hp hq hH hJ hz) (interaction_axis H J)
    (interaction_bound hL hc hm hp hq hH hJ hs hv hj)
  apply he.mono
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)


end Placement

end Inverse

end MMSE
