import MWarmLimit

/-! # The first unmatched log-ratio moment fixes the leading coefficient -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b c d δ s t r x y z h T C : ℝ} {m n k j : ℕ} {f g : ℝ → ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


def firstDiff (F G : ℕ → ℝ) (j : ℕ) := (∀ i < j, F i = G i) ∧ F j ≠ G j

def multiplier (j : ℕ) (a : ℝ) :=
  √(π/2)*(-1:ℝ)^j/(a^(2*j)*2^j*j.factorial)

lemma multiplier_ne (ha : 0 < a) (j : ℕ) : multiplier j a ≠ 0 := by
  unfold multiplier
  exact div_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ (by norm_num))) (by positivity)

namespace Mixture
variable {P : Mixture ι} {Q : Mixture κ}

def evenMoment (P : Mixture ι) (j : ℕ) := P.logMoment (2*j)

lemma first (hp : P.Strip) (hq : Q.Strip) (hne : P.labels ≠ Q.labels) :
    ∃ j, firstDiff P.evenMoment Q.evenMoment j := by
  classical
  have he : ∃ j, P.evenMoment j ≠ Q.evenMoment j := by
    obtain ⟨n,hn⟩ := analytic_deriv_witness (P.analytic hp) (Q.analytic hq)
      (mt labels_iff.mpr hne)
    rw [iteratedDeriv_sub (P.analytic hp).contDiff.contDiffAt
      (Q.analytic hq).contDiff.contDiffAt] at hn
    obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' n
    · exact ⟨j,fun he => hn (by rw [P.moment_even hp,Q.moment_even hq,
        show P.logMoment (2*j) = Q.logMoment (2*j) from he,sub_self])⟩
    rw [P.moment_odd hp,Q.moment_odd hq,sub_self] at hn
    contradiction
  exact ⟨Nat.find he,fun _ hi => not_ne_iff.mp (Nat.find_min he hi),Nat.find_spec he⟩

lemma sound_deriv (hp : P.Strip) (a : ℝ) (n : ℕ) :
    iteratedDeriv n (P.soundAt a) 0 = iteratedDeriv n P.oscillation 0/a^n := by
  rw [show P.soundAt a = fun x => P.oscillation (a⁻¹*x) from
      funext fun x => by rw [soundAt,inv_mul_eq_div],
      iteratedDeriv_comp_const_smul (P.analytic hp).contDiff]
  simp only [smul_eq_mul,mul_zero,inv_pow,inv_mul_eq_div]

lemma sound_factor (hp : P.Strip) (hq : Q.Strip) (a : ℝ)
    (hd : ∀ i < j, P.evenMoment i = Q.evenMoment i) :
    QuotientAt (P.soundAt a-Q.soundAt a) (2*j)
      (((-1:ℝ)^j*(P.evenMoment j-Q.evenMoment j)/a^(2*j))/(2*j).factorial) := by
  have hP := P.analytic_sound hp a
  have hQ := Q.analytic_sound hq a
  have hh (n : ℕ) : iteratedDeriv n (P.soundAt a-Q.soundAt a) 0 =
      (iteratedDeriv n P.oscillation 0 - iteratedDeriv n Q.oscillation 0)/a^n := by
    rw [iteratedDeriv_sub hP.contDiff.contDiffAt hQ.contDiff.contDiffAt,sound_deriv hp,
      sound_deriv hq,sub_div]
  have he : iteratedDeriv (2*j) (P.soundAt a-Q.soundAt a) 0 =
      (-1:ℝ)^j*(P.evenMoment j-Q.evenMoment j)/a^(2*j) := by
    rw [hh,P.moment_even hp,Q.moment_even hq,←mul_sub]
    rfl
  rw [←he]
  refine peano_factor (hP.contDiff.sub hQ.contDiff) (C:=(∑' i, P.w i)+(∑' i, Q.w i))
    (fun x => (abs_sub _ _).trans (add_le_add (P.sound_bound _) (Q.sound_bound _))) ?_
  intro i hi
  obtain ⟨r,rfl|rfl⟩ := Nat.even_or_odd' i
  · rw [hh,P.moment_even hp,Q.moment_even hq,
      show P.logMoment (2*r) = Q.logMoment (2*r) from hd r (by omega),sub_self,zero_div]
  rw [hh,P.moment_odd hp,Q.moment_odd hq,sub_self,zero_div]

theorem first_asymptotic [Countable ι] [Countable κ] (hp : P.Strip) (hq : Q.Strip)
    (hP : ∀ i, P.a i = a) (hQ : ∀ i, Q.a i = a)
    (hd : ∀ i < j, P.evenMoment i = Q.evenMoment i) :
    Tendsto (fun s : ℝ => resolutionFactor j a s*(P.value s-Q.value s)) atTop
      (𝓝 (multiplier j a*(P.evenMoment j-Q.evenMoment j))) := by
  have ht := warm_even (sound_factor hp hq a hd) a
  have he : √(π/2)*((-1:ℝ)^j*(P.evenMoment j-Q.evenMoment j)/a^(2*j))/(2^j*j.factorial) =
      multiplier j a*(P.evenMoment j-Q.evenMoment j) := by unfold multiplier; ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have hm : warm (weightedWave a (P.soundAt a-Q.soundAt a)) s =
      warm (weightedWave a (P.soundAt a)) s - warm (weightedWave a (Q.soundAt a)) s := by
    ext t
    simp only [warm,weightedWave,Pi.sub_apply,mul_sub]
  rw [P.value_at hP hs,Q.value_at hQ hs,←mul_sub,hm,
    integral_sub' (P.warm_int hp a hs) (Q.warm_int hq a hs)]

end Mixture


end MMSE
