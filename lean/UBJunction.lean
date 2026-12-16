import UBHigh

/-! # Integrals on the vertical segment and final real ray -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Mellin

open Complex (I)
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {G : ℂ → ℂ} {L : ℝ}

/-- Integrability along the fixed vertical segment and the remaining real ray. -/
structure Junction (N : ℝ) (F : ℂ → ℂ) : Prop where
  vert : IntervalIntegrable (fun t => F (line (start N) t)) volume (-height) 0
  ray : IntegrableOn (fun x : ℝ => F x) (Ioi (start N))

lemma Junction.add (hF : Junction N F) (hG : Junction N G) : Junction N (F+G) :=
  ⟨hF.vert.add hG.vert, Integrable.add hF.ray hG.ray⟩

lemma Junction.const_mul (hF : Junction N F) (c : ℂ) :
    Junction N (fun s => c * F s) :=
  ⟨hF.vert.const_mul c, Integrable.const_mul hF.ray c⟩

lemma Junction.upper_add (hF : Junction N F) (hG : Junction N G) :
    upper (F+G) (start N) height = upper F (start N) height + upper G (start N) height := by
  simp only [upper,up,Pi.add_apply,intervalIntegral.integral_add hF.vert hG.vert,
    integral_add hF.ray hG.ray]
  ring

lemma upper_const_mul (c : ℂ) (F : ℂ → ℂ) (N : ℝ) :
    upper (fun s => c * F s) (start N) height = c * upper F (start N) height := by
  unfold upper up
  erw [intervalIntegral.integral_const_mul,integral_const_mul]
  rw [mul_add c, mul_left_comm c I]
  rfl

lemma upper_tail (N : ℝ) (ζ : ℂ) (F : ℂ → ℂ) :
    upper (weighted ζ F) (start N) height = tail N ζ F := by
  unfold upper up tail
  erw [intervalIntegral.integral_const_mul]
  rfl

lemma Junction.splice (hF : Junction N F) (ht : 0 ≤ start N)
    (hi : IntegrableOn (fun x : ℝ => F x) (Ioc 0 (start N))) :
    (∫ x : ℝ in Ioi 0, F x) = (∫ x : ℝ in Ioc 0 (start N), F x) -
        up F (start N) height + upper F (start N) height := by
  rw [← Ioc_union_Ioi_eq_Ioi ht,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hF.ray,upper]
  ring

lemma Tilt.vertical (h : Tilt C K N ζ)
    (hF : ∀ s : ℂ, Sector C s → s.re = start N → AnalyticAt ℂ F s) :
    IntervalIntegrable (fun t => weighted ζ F (line (start N) t)) volume (-height) 0 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (neg_nonpos.mpr height_pos.le)]
  intro t ht
  rw [← h.height_eq] at ht
  have hs := h.on_line h.start_pos ht
  exact ((weighted_analytic ζ hs.pos (hF _ hs (line_re _ _))).continuousAt.comp
    (line_deriv _ _).continuousAt).continuousWithinAt

lemma Junction.logistic_model (hN : 10000 ≤ N) (ζ : ℂ) :
    Junction N (weighted ζ (logistic N)) :=
  ⟨vertical_integrable hN ζ,ray_integrable hN ζ⟩


lemma junction_bound (hT : 0 ≤ start N) (hL : 0 ≤ L)
    (hv : IntervalIntegrable (fun t => F (line (start N) t)) volume (-height) 0)
    (hm : AEStronglyMeasurable (fun x : ℝ => F x) (volume.restrict (Ioi (start N))))
    (hb : ∀ t ∈ Icc (-height) 0, ‖F (line (start N) t)‖ ≤ L)
    (hd : ∀ x : ℝ, start N < x → ‖F x‖ ≤ L * Real.exp (-1/100*x)) :
    Junction N F ∧ ‖upper F (start N) height‖ ≤ 120*L := by
  have hc : (-1:ℝ)/100 < 0 := by norm_num
  have hi := Integrable.const_mul (integrableOn_exp_mul_Ioi hc (start N)) L
  have he := (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
    (fun x hx => hd x hx)
  refine ⟨⟨hv,hi.mono' hm he⟩, (norm_add_le _ _).trans
    ((add_le_add (up_norm height_pos.le hb) (norm_integral_le_of_norm_le hi he)).trans ?_)⟩
  rw [integral_const_mul,integral_exp_mul_Ioi hc]
  have hp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le hT)
  linarith [mul_le_mul_of_nonneg_left height_le hL,mul_le_mul_of_nonneg_left hp hL]

end Mellin

end Inverse

end MMSE
