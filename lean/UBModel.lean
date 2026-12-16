import UBJunction

/-! # Exponential accuracy of the three-site Mellin model -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d}
variable (p)

def gapCost (C K : ℝ) :=
  (p.gainCost 1 + p.gainCost (4*C+1)) * (2*p.base.w 1) * Real.exp (slack K)

def residual (N : ℝ) (ζ : ℂ) := Mellin.weighted ζ (p.insertGain N - p.modelGain N)

def modelFactor (N : ℝ) : ℂ := (tiny p.base N : ℂ) / (√(2*π) : ℝ)

lemma model_eq (N : ℝ) (ζ : ℂ) :
    Mellin.weighted ζ (p.modelGain N) =
      fun s => p.modelFactor N * Mellin.weighted ζ (logistic N) s := by
  ext1 s
  unfold Mellin.weighted modelFactor modelGain
  ring

lemma residual_eq (N : ℝ) (ζ : ℂ) :
    p.residual N ζ =
      Mellin.weighted ζ (p.insertGain N) - Mellin.weighted ζ (p.modelGain N) := by
  ext1 s
  simp only [residual, Mellin.weighted, Pi.sub_apply,mul_sub]

lemma gapCost_nonneg (hC : 0 ≤ C) (K : ℝ) : 0 ≤ p.gapCost C K := by
  have hw := p.base.pos 1 p.pos
  have hm := p.gainCost_nonneg zero_le_one
  have hn := p.gainCost_nonneg (show 0 ≤ 4*C+1 by positivity)
  unfold gapCost
  positivity

variable {p}
namespace RegularAt

lemma residual_bound (h : p.RegularAt C N) (hζ : Tilt C K N ζ)
    (hs : Sector C s) (ht : start N ≤ s.re) (ha : ζ.re * s.arg ≤ 0)
    (hb : ‖p.insertGain N s - p.modelGain N s‖ ≤
      (p.gainCost 1 + p.gainCost (4*C+1)) * tiny p.base N * ‖s‖ * Real.exp (-s.re)) :
    ‖p.residual N ζ s‖ ≤
      p.gapCost C K * Real.exp (-9*N/4) * Real.exp (-1/100*s.re) := by
  have hn := h.N_pos
  have hc := h.C_pos
  have hq := p.tiny_pos N
  have hw := p.base.pos 1 p.pos
  have hm := p.gainCost_nonneg zero_le_one
  have hk := p.gainCost_nonneg (show 0 ≤ 4*C+1 by positivity)
  rw [mul_right_comm _ ‖s‖] at hb
  have hu := weighted_large (F:=p.insertGain N - p.modelGain N)
    (by positivity) ((hζ.start_ge.trans ht).trans (Complex.re_le_norm s)) hs.norm_le hζ.im hb
  refine hu.trans ?_
  calc
    _ = p.gapCost C K * Real.exp (-N-s.re+s.re/1000+ζ.re*s.arg) := by
      simp only [gapCost,tiny,sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (p.gapCost C K),← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (p.gapCost_nonneg hc.le K)
      unfold start at ht
      linarith


lemma residual_vert (h : p.RegularAt C N) (hζ : Tilt C K N ζ)
    (ht : t ∈ Icc (-height) 0) :
    ‖p.residual N ζ (line (start N) t)‖ ≤ p.gapCost C K * Real.exp (-9*N/4) := by
  have hline := hζ.on_line hζ.start_pos (t:=t) (by rw [hζ.height_eq]; exact ht)
  have hx : (line (start N) t).re < 7*N/4 := by
    rw [line_re,start]
    linarith [h.N_pos]
  have hr := (line_re (start N) t).ge
  have hs := h.residual_bound hζ hline hr (hζ.attenuate hζ.start_pos ht.2)
  refine (hs ?_).trans (mul_le_of_le_one_right
    (mul_nonneg (p.gapCost_nonneg h.C_pos.le K) (Real.exp_pos _).le)
    (Real.exp_le_one_iff.mpr (by linarith [hline.pos])))
  have hq := p.tiny_pos N
  refine (p.model_error h.base h.small hline hx).trans ?_
  gcongr
  exact le_add_of_nonneg_left (p.gainCost_nonneg zero_le_one)

lemma residual_ray (h : p.RegularAt C N) (hζ : Tilt C K N ζ) (hx : start N < x) :
    ‖p.residual N ζ x‖ ≤ p.gapCost C K * Real.exp (-9*N/4) * Real.exp (-1/100*x) := by
  have hx' := hζ.start_pos.trans hx
  refine h.residual_bound hζ (Sector.ofReal h.level hx') hx.le ?_ ?_
  · rw [Complex.arg_ofReal_of_nonneg hx'.le, mul_zero]
  · rw [Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg hx'.le]
    have hq := p.tiny_pos N
    refine (p.model_error_real N hx').trans ?_
    gcongr
    exact le_add_of_nonneg_right (p.gainCost_nonneg (by linarith [h.C_pos]))


lemma residual_high (h : p.RegularAt C N) (hζ : Tilt C K N ζ) :
    Junction N (p.residual N ζ) ∧ ‖upper (p.residual N ζ) (start N) height‖ ≤
      120 * p.gapCost C K * N^5 * Real.exp (-9*N/4) := by
  have hm : Junction N (Mellin.weighted ζ (p.modelGain N)) := by
    rw [p.model_eq]
    exact (Junction.logistic_model hζ.level ζ).const_mul _
  have hv := hζ.vertical (F:=p.insertGain N) fun s hs he =>
    p.insertGain_analytic h.base h.small hs (by rw [he,start]; linarith [h.N_pos])
  have hh : ContinuousOn (fun x : ℝ => Mellin.weighted ζ (p.insertGain N) x)
      (Ioi (start N)) := by
    intro x hx
    have hx' := hζ.start_pos.trans hx
    have ha : AnalyticAt ℂ (p.insertGain N) x := by
      have hl := h.left.B_analytic (Sector.ofReal (by linarith [h.C_pos,h.large,h.level]) hx')
      rw [h.inserted] at hl
      exact hl.sub (h.base.B_analytic (Sector.ofReal h.level hx'))
    exact ((weighted_analytic ζ hx' ha).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hL := p.gapCost_nonneg h.C_pos.le K
  have h₁ := hv.sub hm.vert
  have h₂ := (hh.aestronglyMeasurable measurableSet_Ioi).sub
    (Integrable.aestronglyMeasurable hm.ray)
  obtain ⟨hi,hu⟩ := junction_bound (F:=p.residual N ζ) (L:=p.gapCost C K * Real.exp (-9*N/4))
    hζ.start_pos.le (by positivity) (by rw [p.residual_eq]; exact h₁)
    (by rw [p.residual_eq]; exact h₂) (fun _ ht => h.residual_vert hζ ht)
    (fun _ hx => h.residual_ray hζ hx)
  rw [← mul_assoc] at hu
  exact ⟨hi, hu.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.N_ge)) (by positivity))⟩

end RegularAt

end Pattern

end Inverse

end MMSE
