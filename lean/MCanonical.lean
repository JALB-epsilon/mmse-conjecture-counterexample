import MPosterior

/-! # The canonical product model and the formula on arbitrary probability spaces -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}

lemma canonical (hi : Integrable (fun x : ℝ => x^2) μ) :
    Channel (μ.prod noise) Prod.fst Prod.snd μ := by
  refine ⟨⟨measurable_fst.aemeasurable,by simp⟩,⟨measurable_snd.aemeasurable,by simp⟩,
    ?_,measurable_fst,measurable_snd,hi⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable,show (fun z : ℝ × ℝ => (z.1,z.2)) = id by rfl]
  simp

lemma risk_int (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    Integrable (risk μ s) := ((canonical hi).formula s).1

lemma risk_nonneg (μ : Measure ℝ) (s y : ℝ) : 0 ≤ risk μ s y := cost_nonneg μ s y _

lemma mmse_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ mmse μ s :=
  integral_nonneg (risk_nonneg μ s)

theorem posterior_integral (hX : Measurable X) (hZ : Measurable Z)
    (hx : HasLaw X μ P) (hz : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X Z P)
    (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    let W := fun x y : ℝ => gaussianPDFReal (√s*x) 1 y
    let A := fun y => (∫ x, W x y*x ∂μ)/(∫ x, W x y ∂μ)
    let F := fun y => ∫ x, W x y*(x-A y)^2 ∂μ
    Integrable F ∧
      (∫ ω, (X ω-P[X | MeasurableSpace.comap (fun ω => √s*X ω + Z ω) inferInstance] ω)^2 ∂P) =
        ∫ y, F y :=
  Channel.formula ⟨hx,hz,hind,hX,hZ,hi⟩ s


end MMSE
