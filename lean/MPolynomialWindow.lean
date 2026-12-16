import MAnnihilate

/-! # Any polynomial accuracy at a separated exponential scale -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b c d δ s t r x y z h T C : ℝ} {m n k i j : ℕ} {f g : ℝ → ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : Finset ℝ}
def returnsZero (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, |f s| < ε

lemma returnsZero.of_limit (h : Tendsto f atTop (𝓝 0)) : returnsZero f := by
  intro ε hε
  exact (h.abs.eventually (gt_mem_nhds (by simpa using hε))).frequently

lemma returnsZero.unique (h : returnsZero f) (ht : Tendsto f atTop (𝓝 c)) : c = 0 := by
  by_contra hc
  have hx := half_pos (abs_pos.mpr hc)
  obtain ⟨s,h1,h2⟩ := ((h _ hx).and_eventually
    (ht.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hc))))).exists
  exact (lt_asymm h1 h2)

lemma returnsZero.weaker (h : returnsZero (fun s => resolutionFactor j d s*f s)) (hi : i ≤ j) :
    returnsZero (fun s => resolutionFactor i d s*f s) := by
  intro ε hε
  exact ((h _ hε).and_eventually (eventually_ge_atTop (1:ℝ))).mono fun s ⟨hs,hs'⟩ => by
    have hp : 0 < s := lt_of_lt_of_le zero_lt_one hs'
    rw [abs_mul,abs_of_pos (resolutionFactor_pos _ _ hp)] at hs ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hs' hi) (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
      (abs_nonneg _)) hs

lemma moments_of_window (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ) (hd : 0 < d) (hu : d < 2*δ)
    (hm : SingleLength μ d δ) (hn : SingleLength ν d δ)
    (he : returnsZero (fun s => resolutionFactor k d s*(mmse μ s-mmse ν s))) :
    ∀ j ≤ k, (H.mix hδ).evenMoment j = (J.mix hδ).evenMoment j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjk
    have h0 := gap_leading hi hj H J hδ hd hu hm hn (j:=j)
      (fun i ht => ih i ht (ht.le.trans hjk))
    have hz := (returnsZero.weaker (f:=fun s => mmse μ s-mmse ν s) he hjk).unique h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (multiplier_ne hd j))

lemma window_of_moments (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ δ) (J : Spaced ν δ) (hδ : 0 < δ) (hd : 0 < d) (hu : d < 2*δ)
    (hm : SingleLength μ d δ) (hn : SingleLength ν d δ)
    (he : ∀ j ≤ k, (H.mix hδ).evenMoment j = (J.mix hδ).evenMoment j) :
    Tendsto (fun s => resolutionFactor k d s*(mmse μ s-mmse ν s)) atTop (𝓝 0) := by
  have h0 := gap_leading hi hj H J hδ hd hu hm hn (j:=k) (fun i ht => he i ht.le)
  rwa [he k le_rfl,sub_self,mul_zero] at h0

lemma Mixture.labels_of_truncation {P : Mixture ι} {Q : Mixture κ}
    (hp : P.Strip) (hq : Q.Strip) (h : ∀ i, P.r i^2 ∈ L)
    (he : ∀ j ≤ 2*L.card, P.evenMoment j = Q.evenMoment j) : P.labels = Q.labels := by
  by_contra hn
  obtain ⟨j,hj⟩ := Mixture.first hp hq hn
  rcases Mixture.first_bound hp hq h hj with hlt|⟨hjk,_⟩
  · exact hj.2 (he j hlt.le)
  exact hj.2 (he j hjk.le)

end MMSE
