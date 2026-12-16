import MCommon

/-! # Identification from an arbitrary arithmetic tail of SNRs -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def agree (μ ν : Measure ℝ) (b h : ℝ) := ∀ᶠ n : ℕ in atTop,
  mmse μ (b+h*n) = mmse ν (b+h*n)

lemma snr_limit (b : ℝ) (hh : 0 < h) :
    Tendsto (fun n : ℕ => b+h*n) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hh)

namespace agree
variable (he : agree μ ν b h) (hh : 0 < h)
include he hh
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma tail : ∃ s : ℝ, 1 ≤ s ∧ ∀ n : ℕ, mmse μ (s+h*n) = mmse ν (s+h*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and ((snr_limit b hh).eventually (eventually_ge_atTop 1)))
  refine ⟨b+h*N,(hN N le_rfl).2,fun n => ?_⟩
  have ha := (hN (N+n) (Nat.le_add_right _ _)).1
  simpa only [Nat.cast_add,mul_add,←add_assoc] using ha

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma often : ∃ᶠ s : ℝ in atTop, mmse μ s = mmse ν s := by
  rw [frequently_atTop]
  intro c
  obtain ⟨n,hn,hc⟩ := (he.and ((snr_limit b hh).eventually (eventually_ge_atTop c))).exists
  exact ⟨_,hc,hn⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma once : ∃ s : ℝ, 0 < s ∧ mmse μ s = mmse ν s :=
  ((he.often hh).and_eventually (eventually_gt_atTop 0)).exists.imp fun _ h => h.symm

lemma spaced (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (hd : 0 < d) (H : Spaced μ d) :
    Spaced ν d := transfer hi hj hd H (he.often hh)
end agree

open Edge
lemma spread_rate (hd : 0 < d) : rate d < rate (2*d) := by unfold rate; nlinarith

omit [IsProbabilityMeasure μ] in
lemma edge_rate (e : Edge μ d) : rate (gap e) < rate (2*d) := by
  unfold rate
  nlinarith [gap_pos e,short e]

lemma difference_short (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (hd : 0 < d)
    (H : Spaced μ d) (J : Spaced ν d) (hs : 1 ≤ s) (he : mmse μ s = mmse ν s) :
    |(J.mix hd).value s-(H.mix hd).value s| ≤
      |tailMass (2*d)| *Real.exp (-s*rate (2*d)) := by
  have hu : 0 < s := by linarith
  rw [H.mix_value hd hi hu,J.mix_value hd hj hu]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [rate,abs_le]
  constructor <;> linarith [H.residual_nonneg hd hi s,J.residual_nonneg hd hj s,
    H.residual hd hi hs,J.residual hd hj hs]

lemma agree.recover (he : agree μ ν b h) (hh : 0 < h)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (hd : 0 < d) (H : Spaced μ d) (hc : common μ d r) :
    Spaced ν d ∧ common ν d r ∧ weight ν d = weight μ d ∧
    ∀ s > 0, shortMM ν d s = shortMM μ d s := by
  have J := he.spaced hh hi hj hd H
  obtain ⟨s,hs,he'⟩ := he.tail hh
  have hb (n : ℕ) : |(J.mix hd).value (s+h*n)-(H.mix hd).value (s+h*n)| ≤
      (|tailMass (2*d)| *Real.exp (-s*rate (2*d)))*Real.exp (-h*rate (2*d))^n := by
    rw [mul_assoc,←Real.exp_nat_mul,←Real.exp_add,
      show -s*rate (2*d)+n*(-h*rate (2*d)) = -(s+h*n)*rate (2*d) by ring]
    exact difference_short hi hj hd H J (by linarith [mul_nonneg hh.le (Nat.cast_nonneg (α:=ℝ) n)])
      (he' n)
  obtain ⟨ha,hr,hw,hv⟩ := Mixture.recover_common hh (by linarith : 0 < s)
    (by positivity) hb hd (spread_rate hd) (fun e => edge_rate e) hc.1 (r:=r) hc.2
  refine ⟨J,⟨ha,hr⟩,?_,fun u hu => ?_⟩
  · rw [J.mix_weight hd ha,H.mix_weight hd hc.1] at hw
    exact mul_left_cancel₀ hd.ne' hw
  rw [←J.mix_value hd hj hu,←H.mix_value hd hi hu,hv]


end MMSE
