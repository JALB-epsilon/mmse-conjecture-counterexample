import MOneSided

/-! # Sharp exponential comparison and identification with one additional inequality -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d a b h t u : ℝ} {n m i j k : ℕ}
variable {T C δ r : ℝ}
def Reference (μ : Measure ℝ) (a d : ℝ) :=
  μ.support = {a,a+d} ∨ ∃ m, UniformGrid μ a d m

omit [IsProbabilityMeasure μ] in
lemma reference_of (hd : 0 < d) (hμ : μ.support = {a,a+d} ∨
      ∃ m : ℕ, 0 < m ∧ μ.support = {x | ∃ i : ℕ, i < m ∧ x = a+i*d} ∧
        ∀ x ∈ μ.support, μ.real {x} = (m:ℝ)⁻¹) :
    Reference μ a d := by
  rcases hμ with h|⟨m,hm,h,hp⟩
  · exact Or.inl h
  rw [←grid_set] at h
  exact Or.inr ⟨m,hd,hm,h,hp⟩

lemma Reference.finite (hμ : Reference μ a d) : Integrable (fun x : ℝ => x^2) μ := by
  apply finite_second
  rcases hμ with h|⟨m,U⟩
  · rw [h];simp
  rw [U.support]
  exact Finset.finite_toSet _

omit [IsProbabilityMeasure μ] in
lemma Reference.spaced (hμ : Reference μ a d) (hd : 0 < d) : Spaced μ d := by
  rcases hμ with h|⟨m,U⟩
  · simpa only [add_sub_cancel_left] using two_gap (show a < a+d by linarith) h
  exact U.runs.sep

lemma precise.extremal (he : precise μ ν b h T) (hh : 0 < h)
    (hj : Integrable (fun x : ℝ => x^2) ν)
    (hd : 0 < d) (hμ : Reference μ a d) (ht : rate d < T) :
    (∀ s ≥ 0, mmse μ s ≤ mmse ν s) ∧
    (∀ s ≥ 0, mmse ν s ≤ mmse μ s → congruent μ ν) := by
  have hi := hμ.finite
  rcases hμ with h|⟨m,U⟩
  · exact he.binary hh hi hj (show a < a+d by linarith) h (by simpa using ht)
  obtain ⟨hl,hr⟩ := he.progression hh hi hj U ht
  refine ⟨fun s _ => hl s,fun s _ hs => ?_⟩
  obtain ⟨c,hc⟩ := hr s hs
  exact ⟨c,1,Or.inl rfl,by simpa only [one_mul] using hc⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

variable (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
include hX hZ hx hz hind

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {Y W : Ξ → ℝ}
    (hY : Measurable Y) (hW : Measurable W)
    (hy : HasLaw Y ν Q) (hw : HasLaw W (gaussianReal 0 1) Q) (hind' : IndepFun Y W Q)
    (hj : Integrable (fun x : ℝ => x^2) ν)
include hY hW hy hw hind' hj

/-- At any exponential accuracy above the leading rate, the reference minimizes
the entire curve. One inequality in the opposite direction gives identification. -/
theorem extremal_A (hd : 0 < d) (hμ : μ.support = {a,a+d} ∨
      ∃ m : ℕ, 0 < m ∧ μ.support = {x | ∃ i : ℕ, i < m ∧ x = a+i*d} ∧
        ∀ x ∈ μ.support, μ.real {x} = (m:ℝ)⁻¹)
    (hh : 0 < h) (ht : d^2/8 < T)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |(∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(b+h*n)*X ω + Z ω) inferInstance] ω)^2 ∂P) -
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(b+h*n)*Y ω + W ω) inferInstance] ω)^2 ∂Q)| ≤ C*Real.exp (-(b+h*n)*T)) :
    (∀ s : ℝ, 0 ≤ s → (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) ≤
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) ∧
    (∀ s : ℝ, 0 ≤ s → (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(s)*Y ω + W ω) inferInstance] ω)^2 ∂Q) ≤
      (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(s)*X ω + Z ω) inferInstance] ω)^2 ∂P) → ∃ c η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => c+η*x)) ∧
    ((∫ x, (x-(∫ t, t ∂ν))^2 ∂ν) ≤ (∫ x, (x-(∫ t, t ∂μ))^2 ∂μ) →
      ∃ c η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => c+η*x)) := by
  have U := reference_of hd hμ
  have A : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,U.finite⟩
  have B : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  obtain ⟨C,hC,he⟩ := he
  have ha : precise μ ν b h T := by
    refine ⟨C,hC,he.mono fun n hn => ?_⟩
    rw [←(A.formula _).2,←(B.formula _).2]
    exact hn
  obtain ⟨hl,hr⟩ := ha.extremal hh hj hd U ht
  refine ⟨fun s hs => (A.formula s).2.trans_le ((hl s hs).trans_eq (B.formula s).2.symm),
    fun s hs hv => hr s hs ((B.formula s).2.symm.trans_le (hv.trans_eq (A.formula s).2)),
    fun hv => hr 0 le_rfl ?_⟩
  rwa [zero_mmse,zero_mmse]
end


end MMSE
