import MZero

/-! # An extremal characterization from perturbed samples -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d a b h t u : ℝ} {n m i j k : ℕ}
variable {T C δ r : ℝ}

open Edge

lemma Spaced.scaled (H : Spaced μ δ) (hδ : 0 < δ)
    (ha : ∀ e : Edge μ δ, gap e = d) : (∑' e, (H.mix hδ).w e) = d*weight μ δ := by
  rw [weight,←tsum_mul_left]
  exact tsum_congr fun e => by change gap e*w e = _;rw [ha]

lemma precise.recover (he : precise μ ν b h T) (hh : 0 < h)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (hd : 0 < d) (H : Spaced μ d) (hc : common μ d r) (hδ : 0 < δ)
    (hl : δ ≤ d) (hs : d < 2*δ) (ht : rate (2*δ) ≤ T) :
    Spaced ν d ∧ narrow ν d δ r ∧ weight ν δ = weight μ δ ∧
    ∀ s ≥ 0, shortMM ν δ s = shortMM μ δ s := by
  have hu := rate_increasing hd hs
  have J := he.separation hh hj H hd (hu.le.trans ht) hi
  let A := H.weaken hl
  let B := J.weaken hl
  have hn := narrow_of_common hc hl
  obtain ⟨u,C,h1,hC,ha⟩ := he.tail hh ht
  have hb (n : ℕ) : |(B.mix hδ).value (u+h*n)-(A.mix hδ).value (u+h*n)| ≤
      ((C+|tailMass (2*δ)|)*Real.exp (-u*rate (2*δ)))*Real.exp (-h*rate (2*δ))^n := by
    rw [mul_assoc,←Real.exp_nat_mul,←Real.exp_add,
      show -u*rate (2*δ)+n*(-h*rate (2*δ)) = -(u+h*n)*rate (2*δ) by ring]
    exact difference_approx hi hj hδ A B (h1.trans (le_add_of_nonneg_right (by positivity))) (ha n)
  obtain ⟨hg,hr,hw,hv⟩ := Mixture.recover_common hh (by linarith : 0 < u)
    (by positivity) hb hd hu (fun e => edge_rate e) hn.1 (r:=r) hn.2
  refine ⟨J,⟨hg,hr⟩,?_,fun v hv' => ?_⟩
  · rw [B.scaled hδ hg,A.scaled hδ hn.1] at hw
    exact mul_left_cancel₀ hd.ne' hw
  rcases hv'.eq_or_lt with heq|hpos
  · subst v
    rw [zero_short hi A hδ hn,zero_short hj B hδ (d:=d) (r:=r) ⟨hg,hr⟩]
    rw [B.scaled hδ hg,A.scaled hδ hn.1] at hw
    rw [mul_left_cancel₀ hd.ne' hw]
  rw [←B.mix_value hδ hj hpos,←A.mix_value hδ hi hpos,hv]

lemma precise.binary (he : precise μ ν b h T) (hh : 0 < h)
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (hx : x < z) (hμ : μ.support = {x,z}) (ht : rate (z-x) < T) :
    (∀ s ≥ 0, mmse μ s ≤ mmse ν s) ∧
    (∀ s ≥ 0, mmse ν s ≤ mmse μ s → congruent μ ν) := by
  let d := z-x
  have hd : 0 < d := sub_pos.mpr hx
  have H : Spaced μ d := two_gap hx hμ
  let e := two_edge hx hμ
  have hs : μ.support = {L e,R e} := hμ
  obtain ⟨δ,hδ,hl,hcut,hT⟩ := cutoff hd ht
  obtain ⟨J,hc,hw,hv⟩ := he.recover hh hi hj hd H (two_common e hs rfl) hδ hl hcut hT
  let A := H.weaken hl
  let B := J.weaken hl
  let u : Edge μ δ := ⟨(x,z),by rw [hμ];simp,by rw [hμ];simp,hx,hcut⟩
  have hu : μ.support = {L u,R u} := hμ
  have ht' (s) (hs : 0 ≤ s) : mmse μ s = shortMM ν δ s :=
    (two_exact hδ A hi u hu s).trans (hv s hs).symm
  refine ⟨fun s hs => (ht' s hs).trans_le (B.residual_nonneg hδ hj s),fun s hs hh' => ?_⟩
  obtain ⟨f⟩ := edge_nonempty ((A.weight_pos hδ u).trans_eq hw.symm)
  have hf := B.short_exact hδ hj f (hh'.trans_eq (ht' s hs))
  rw [two_weight f hf,two_weight u hu] at hw
  exact two_match hδ A B u f hu (hc.1 f) hw (hc.2 f)


end MMSE
