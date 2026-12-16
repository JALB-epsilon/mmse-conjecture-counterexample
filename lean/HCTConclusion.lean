import HCTWatson

/-! # The high-signal alternative for finite laws -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace High

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma congruent_of_tail (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (ht : ∀ᶠ s : ℝ in atTop, mmse μ s = mmse ν s) : congruent μ ν := by
  refine Low.near_zero hμ hν (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact eq_of_tail hμ hν ht hs

lemma separated_of_limit {f g : ℝ → ℝ} {H c : ℝ} {j : ℕ} (hc : c ≠ 0)
    (hl : Tendsto (fun s : ℝ => (√s)^j * Real.exp (s*H) * (f s - g s))
      atTop (𝓝 c)) : ∀ᶠ s : ℝ in atTop, f s ≠ g s := by
  filter_upwards [hl.eventually_ne hc] with s hs
  intro he
  exact hs (by rw [he, sub_self, mul_zero])

/-- Any nonnegative-rate alternative for incongruent finite laws has a strictly positive rate.
The order constraint passes unchanged to the sharp equivalent. -/
theorem sharp_finite (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (hn : ¬ congruent μ ν) {P : ℕ → Prop}
    (ha : (∀ᶠ s : ℝ in atTop, mmse μ s - mmse ν s = 0) ∨
      ∃ H : ℝ, 0 ≤ H ∧ ∃ j : ℕ, P j ∧ ∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun s : ℝ => (√s)^j * Real.exp (s*H) * (mmse μ s - mmse ν s))
          atTop (𝓝 c)) :
    (∃ H : ℝ, 0 < H ∧ ∃ j : ℕ, P j ∧ ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun s : ℝ => (√s)^j * Real.exp (s*H) * (mmse μ s - mmse ν s))
        atTop (𝓝 c)) ∧
      {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Finite := by
  rcases ha with he | ⟨H,hH,j,hj,c,hc,hl⟩
  · exact (hn (congruent_of_tail hμ hν (he.mono fun _ h => sub_eq_zero.mp h))).elim
  exact ⟨⟨H, positive_height hμ hν hH hc hl, j, hj, c, hc, hl⟩,
    finite_intersections hμ hν hn (separated_of_limit hc hl)⟩

/-- The density criterion gives the high-signal equivalent and the finite intersection property. -/
theorem sharp_of_laplace (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (hn : ¬ congruent μ ν) {r : ℝ → ℝ} {s₀ : ℝ}
    (hInt : Integrable (fun u : ℝ => Real.exp (-s₀*u) * r u))
    (hNeg : ∀ u < 0, r u = 0)
    (hlocal : ∀ a : ℝ, 0 ≤ a → ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, t * r (a+t^2) = g t)
    (hrepr : ∀ᶠ s : ℝ in atTop, mmse μ s - mmse ν s =
      √s * ∫ u : ℝ, Real.exp (-s*u) * r u) :
    (∃ H : ℝ, 0 < H ∧ ∃ j : ℕ, ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun s : ℝ => (√s)^j * Real.exp (s*H) * (mmse μ s - mmse ν s))
        atTop (𝓝 c)) ∧
      {s : ℝ | 0 < s ∧ mmse μ s = mmse ν s}.Finite := by
  have ha := laplace_alternative (f := fun s => mmse μ s - mmse ν s) hInt hNeg hlocal hrepr
  simpa only [true_and] using
    sharp_finite hμ hν hn (P := fun _ => True) (by simpa only [true_and] using ha)

end High

end MMSE
