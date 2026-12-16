import MTwo

/-! # Binary identification against every input with finite second moment -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

open Edge
lemma binary_law (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (hx : x < z) (hμ : μ.support = {x,z})
    (hh : 0 < h) (he : agree μ ν b h) : congruent μ ν := by
  let d := z-x
  have hd : 0 < d := sub_pos.mpr hx
  have H : Spaced μ d := two_gap hx hμ
  let e := two_edge hx hμ
  have hs : μ.support = {L e,R e} := hμ
  obtain ⟨J,hc,hw,hv⟩ := he.recover hh hi hj hd H (two_common e hs rfl)
  obtain ⟨f⟩ := edge_nonempty ((H.weight_pos hd e).trans_eq hw.symm)
  obtain ⟨s,hs',h⟩ := he.once hh
  have ht : mmse ν s = shortMM ν d s :=
    h.symm.trans ((two_exact hd H hi e hs s).trans (hv s hs').symm)
  have hf := J.short_exact hd hj f ht.le
  rw [two_weight f hf,two_weight e hs] at hw
  exact two_match hd H J e f hs (hc.1 f) hw (hc.2 f)

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

variable (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
    (hi : Integrable (fun x : ℝ => x^2) μ)
include hX hZ hx hz hind hi

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {Y W : Ξ → ℝ}
    (hY : Measurable Y) (hW : Measurable W)
    (hy : HasLaw Y ν Q) (hw : HasLaw W (gaussianReal 0 1) Q) (hind' : IndepFun Y W Q)
    (hj : Integrable (fun x : ℝ => x^2) ν)
include hY hW hy hw hind' hj

/-- Two-point inputs are determined, up to translation and reflection, by
a tail of any arithmetic progression of signal-to-noise ratios. -/
theorem binary_identification (hxz : x < z) (hμ : μ.support = {x,z})
    (hh : 0 < h) (he : ∀ᶠ n : ℕ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(b+h*n)*X ω + Z ω) inferInstance] ω)^2 ∂P) =
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(b+h*n)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) :
    ∃ c η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => c+η*x) := by
  have C : Channel P X Z μ := ⟨hx,hz,hind,hX,hZ,hi⟩
  have D : Channel Q Y W ν := ⟨hy,hw,hind',hY,hW,hj⟩
  have hm : agree μ ν b h :=
    he.mono fun _ hv => (C.formula _).2.symm.trans (hv.trans (D.formula _).2)
  exact binary_law hi hj hxz hμ hh hm

theorem binary_integer (hxz : x < z) (hμ : μ.support = {x,z})
    (he : ∀ᶠ n : ℕ in atTop, (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √(n)*X ω + Z ω) inferInstance] ω)^2 ∂P) =
      (∫ ω, (Y ω-Q[Y | MeasurableSpace.comap (fun ω => √(n)*Y ω + W ω) inferInstance] ω)^2 ∂Q)) :
    ∃ c η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => c+η*x) := by
  apply binary_identification (b:=0) hX hZ hx hz hind hi hY hW hy hw hind' hj hxz hμ
    (show 0 < (1:ℝ) by norm_num)
  simpa only [one_mul,zero_add] using he
end


end MMSE
