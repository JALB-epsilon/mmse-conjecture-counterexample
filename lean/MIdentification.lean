import MProgression

/-! # Identification on arithmetic tails against unrestricted finite-variance competitors -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


lemma finite_second {μ : Measure ℝ} [IsProbabilityMeasure μ] (hf : μ.support.Finite) :
    Integrable (fun x : ℝ => x^2) μ := by
  have hi : IntegrableOn (fun x : ℝ => x^2) μ.support μ :=
    (show Continuous (fun x : ℝ => x^2) by fun_prop).continuousOn.integrableOn_compact hf.isCompact
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (s:=μ.support) (Measure.support_mem_ae (μ:=μ))] at hi

lemma grid_set (a d : ℝ) (m : ℕ) :
    (grid a d m : Set ℝ) = {x | ∃ i : ℕ, i < m ∧ x = a+i*d} := by
  ext x
  exact grid_mem

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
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

/-- The sample offset can be arbitrary. Only translation remains for a uniform progression. -/
theorem progression_identification (hd : 0 < d) (hm : 0 < m)
    (hμ : μ.support = {x | ∃ i : ℕ, i < m ∧ x = a+i*d})
    (hp : ∀ x ∈ μ.support, μ.real {x} = (m:ℝ)⁻¹)
    (hh : 0 < h) (he : ∀ᶠ n : ℕ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(b+h*n)*X ω + Z ω) inferInstance] ω)^2 ∂P) =
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(b+h*n)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) :
    ∃ c : ℝ, ν = μ.map (fun x => c+x) := by
  rw [←grid_set] at hμ
  have U : UniformGrid μ a d m := ⟨hd,hm,hμ,hp⟩
  have hi := finite_second (μ:=μ) (by rw [hμ];exact Finset.finite_toSet _)
  have C : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have D : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hm' : agree μ ν b h :=
    he.mono fun _ hv => (C.formula _).2.symm.trans (hv.trans (D.formula _).2)
  exact U.identify hi hj hh hm'

/-- A tail of Gaussian-channel MMSE samples suffices for either reference class.
All input and noise variables may be defined on separate probability spaces for the two channels. -/
theorem identification_A
    (hμ : (∃ x z : ℝ, x < z ∧ μ.support = {x,z}) ∨
      (∃ (a d : ℝ) (m : ℕ), 0 < d ∧ 0 < m ∧
        μ.support = {x | ∃ i : ℕ, i < m ∧ x = a+i*d} ∧
        ∀ x ∈ μ.support, μ.real {x} = (m:ℝ)⁻¹))
    (hh : 0 < h) (he : ∀ᶠ n : ℕ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(b+h*n)*X ω + Z ω) inferInstance] ω)^2 ∂P) =
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(b+h*n)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) :
    ∃ c η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => c+η*x) := by
  rcases hμ with ⟨x,z,hxz,hs⟩|⟨a,d,m,hd,hm,hs,hp⟩
  · have hi := finite_second (μ:=μ) (by rw [hs];simp)
    exact binary_identification hX hZ hx hz hind hi hY hW hy hw hind' hj hxz hs hh he
  obtain ⟨c,hc⟩ := progression_identification hX hZ hx hz hind hY hW hy hw hind' hj hd hm hs hp hh he
  exact ⟨c,1,Or.inl rfl,by simpa only [one_mul] using hc⟩


end MMSE
