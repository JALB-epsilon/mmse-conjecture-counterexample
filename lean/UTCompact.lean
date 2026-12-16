import UTSetup
import UCNonzero

/-! # Two holomorphic coefficients on any compact frequency range -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Complex (I)
variable {k J : ℕ} {d H L N M K R j B C h : ℝ} {ζ : ℂ} {p : Pattern k d}
variable {S : Set ℂ}

def scoreDifference (p : Pattern k d) (N M : ℝ) (ζ : ℂ) :=
  p.score N ζ / (tiny p.base N : ℂ) - p.score M ζ / (tiny p.base M : ℂ)

/-- A single fixed linear combination works simultaneously on the compact set. -/
theorem difference_nonzero (p : Pattern k d) (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ))
    (hc : IsCompact S) (hs : ∀ ζ ∈ S, |ζ.im| ≤ K) :
    ∃ h : ℝ, 1 < h ∧ ∀ᶠ N : ℝ in atTop, ∀ ζ ∈ S, p.scoreDifference N (h*N) ζ ≠ 0 := by
  obtain ⟨h, hh, he⟩ := gate_nonzero_on_compact hc
  refine ⟨h, hh, ?_⟩
  have hev : ∀ᶠ z : ℝ × ℂ in atTop ×ˢ 𝓝ˢ S,
      p.scoreDifference z.1 (h*z.1) z.2 ≠ 0 := by
    rw [hc.prod_nhdsSet_eq_biSup]
    refine eventually_iSup.mpr fun ζ => eventually_iSup.mpr fun hz => ?_
    filter_upwards [(p.score_gap hK hk hh.le (hs ζ hz)).eventually (eventually_ne_nhds
      (show -(∫ u in (2:ℝ)..2*h, (u : ℂ)^(-I*ζ)) ≠ 0 from he ζ hz))] with z hn
    intro he'
    exact hn (mul_eq_zero_of_right _ he')
  exact hev.curry.mono fun _ hw => hw.self_of_nhdsSet

theorem inverse_compact (p : Pattern k d) (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ))
    (ha : ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ K → AnalyticAt ℂ (p.score N) ζ)
    (H : ℝ) (hc : IsCompact S) (hs : ∀ ζ ∈ S, |ζ.im| ≤ K) :
    ∃ N M : ℝ, ∃ a b : ℂ → ℂ, H ≤ N ∧ H ≤ M ∧ AnalyticOnNhd ℂ a S ∧
      AnalyticOnNhd ℂ b S ∧ ∀ ζ ∈ S, a ζ * p.score N ζ + b ζ * p.score M ζ = 1 := by
  obtain ⟨h,hh,he⟩ := p.difference_nonzero hK hk hc hs
  have ht : Tendsto (fun N : ℝ => h*N) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  obtain ⟨N,hn,hN,hM,hl,hr⟩ := (he.and (ha.and ((ht.eventually ha).and
    ((eventually_ge_atTop H).and (ht.eventually (eventually_ge_atTop H)))))).exists
  let M := h*N
  have hd : AnalyticOnNhd ℂ (p.scoreDifference N M)⁻¹ S := by
    intro ζ hz
    exact ((hN ζ (hs ζ hz)).div_const.sub
      (hM ζ (hs ζ hz)).div_const).inv (hn ζ hz)
  refine ⟨N, M, fun z => (p.scoreDifference N M z)⁻¹ / (tiny p.base N : ℂ),
    fun z => -(p.scoreDifference N M z)⁻¹ / (tiny p.base M : ℂ),
    hl, hr, fun z hz => (hd z hz).div_const, fun z hz => (hd z hz).neg.div_const, ?_⟩
  intro ζ hz
  refine Eq.trans ?_ (inv_mul_cancel₀ (hn ζ hz))
  unfold M scoreDifference
  ring


theorem bounded_inverse (p : Pattern k d) (hk : 2*(250000+2) < (k:ℝ))
    (ha : ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ 250000 → AnalyticAt ℂ (p.score N) ζ)
    (H R : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℝ, |j| ≤ R →
      ∃ N₁ N₂ : ℝ, ∃ a₁ a₂ : ℂ → ℂ,
      p.LocalInverse H L j N₁ a₁ ∧ p.LocalInverse H L j N₂ a₂ ∧
      ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
        a₁ z * p.score N₁ z + a₂ z * p.score N₂ z = 1 := by
  let S := {z : ℂ | |z.re| ≤ R+200000 ∧ |z.im| ≤ 100000}
  have hc : IsCompact S := by
    refine (isCompact_closedBall (0:ℂ) (R+200000+100000)).of_isClosed_subset
      ((isClosed_le Complex.continuous_re.abs continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const)) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 hz.2)
  obtain ⟨N,M,a,b,hN,hM,ha',hb,he⟩ := p.inverse_compact (by norm_num) hk ha H hc
    (fun z hz => by linarith [hz.2])
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn ha'.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hb.continuousOn

  have h₁ : Tendsto (fun L : ℝ => Real.exp (L/100)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 100))
  have h₂ : Tendsto (fun L : ℝ => 500*L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 500)
  filter_upwards [h₁.eventually (eventually_ge_atTop A),h₁.eventually (eventually_ge_atTop B),
    h₂.eventually (eventually_ge_atTop N),h₂.eventually (eventually_ge_atTop M)]
      with L hLA hLB hLN hLM
  intro j hj
  have hin (z : ℂ) (hz : |z.re-j| ≤ 200000) (hi : |z.im| ≤ 100000) : z ∈ S := by
    refine ⟨?_,hi⟩
    have htri := abs_add_le j (z.re-j)
    rw [add_sub_cancel] at htri
    linarith
  have hC : Real.exp (L/100) ≤ cost j * Real.exp (L/100) :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
  exact ⟨N,M,a,b,⟨hN,hLN,fun z hr hi => ha' z (hin z hr hi),
    fun z hr hi => (hA z (hin z hr hi)).trans (hLA.trans hC)⟩,
    ⟨hM,hLM,fun z hr hi => hb z (hin z hr hi),
    fun z hr hi => (hB z (hin z hr hi)).trans (hLB.trans hC)⟩,
    fun z hr hi => he z (hin z hr hi)⟩

end Pattern

end Inverse

end MMSE
