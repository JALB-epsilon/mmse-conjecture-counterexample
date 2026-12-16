import UBLocal

/-! # The ordinary part of the perturbation above the junction -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Pattern

open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d}

def ordinaryCost (C K : ℝ) := 4 * (10:ℝ)^10 * C^4 * Real.exp (slack K)

lemma ordinaryCost_nonneg (C K : ℝ) : 0 ≤ ordinaryCost C K := by
  unfold ordinaryCost
  positivity

namespace RegularAt

lemma ordinary_raw (h : p.RegularAt C N) (hs : Sector C s) :
    ‖p.ordinaryGain N s‖ ≤ 4 * (10:ℝ)^10 * C^4 * Real.exp (-s.re/128) := by
  have hu (P : Cloud) (hp : P.Controlled C) (hsp : P.Spaced 1) :
      ‖P.B s‖ ≤ 10^10 * C^4 * Real.exp (-s.re/128) * 2 := by
    have h₁ := hp.B_spacing hs zero_le_one hsp
    rw [one_pow,mul_one] at h₁
    refine h₁.trans (mul_le_mul ?_ hp.total_le P.total_pos.le (by positivity))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [Complex.re_le_norm s])) (by positivity)
  exact (norm_sub_le (p.base.B s) ((p.right N).B s)).trans
    ((add_le_add (hu _ h.base p.spaced) (hu _ h.right h.spaceR)).trans_eq (by ring))

lemma ordinary_weight (h : p.RegularAt C N) (hζ : Tilt C K N ζ) (hs : Sector C s)
    (ht : start N ≤ s.re) :
    ‖Mellin.weighted ζ (p.ordinaryGain N) s‖ ≤
      ordinaryCost C K * Real.exp (-1/256*s.re) * Real.exp (ζ.re * s.arg) := by
  have hl := (hζ.start_ge.trans ht).trans (Complex.re_le_norm s)
  have hu := h.ordinary_raw hs
  have hb := weighted_large (by positivity) hl hs.norm_le hζ.im
    (hu.trans (le_mul_of_one_le_right (by positivity) hl))
  refine hb.trans ?_
  rw [mul_assoc _ (Real.exp (-s.re/128)),← Real.exp_add,
    ordinaryCost,mul_assoc _ (Real.exp (slack K)),← Real.exp_add,
    mul_assoc _ (Real.exp (slack K + _)),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.pos])) (by positivity)


lemma ordinary_analytic (h : p.RegularAt C N) (hs : Sector C s) :
    AnalyticAt ℂ (p.ordinaryGain N) s := (h.base.B_analytic hs).sub (h.right.B_analytic hs)

lemma ordinary_high (h : p.RegularAt C N) (hζ : Tilt C K N ζ) :
    IntegrableOn (fun x : ℝ => Mellin.weighted ζ (p.ordinaryGain N) x) (Ioi (start N)) ∧
    ‖upper (Mellin.weighted ζ (p.ordinaryGain N)) (start N) height‖ ≤
      512 * ordinaryCost C K * N^5 * Real.exp (-9*N/4) := by
  let F := Mellin.weighted ζ (p.ordinaryGain N)
  have ha (x : ℝ) (hx : start N ≤ x) : Along F (steep N) x :=
    hζ.along (hζ.start_pos.trans_le hx) fun _ hs _ => h.ordinary_analytic hs
  have hb (x : ℝ) (hx : start N ≤ x) (s : ℂ) (hs : Sector C s) (he : s.re = x) :
      ‖F s‖ ≤ ordinaryCost C K * Real.exp (-1/256*x) * Real.exp (ζ.re * s.arg) := by
    subst x
    exact h.ordinary_weight hζ hs hx
  have hn := h.N_pos
  have hv := ordinaryCost_nonneg C K
  have hd (x : ℝ) (hx : start N ≤ x) :
      ‖bent F (steep N) x‖ ≤ 2 * ordinaryCost C K * Real.exp (-5*N/2) *
        Real.exp (-1/256*x) := by
    refine (hζ.bent_le (hζ.start_pos.trans_le hx)
      (mul_nonneg hv (Real.exp_pos _).le) (hb x hx)).trans_eq ?_
    ring
  obtain ⟨hi,hu⟩ := rotate_high hζ.start_pos.le hζ.pos.le (by norm_num : (-1:ℝ)/256 < 0)
    hv (by positivity) ha
    (fun x hx _ ht => hζ.line_le (hζ.start_pos.trans_le hx) ht
      (mul_nonneg hv (Real.exp_pos _).le) (hb x hx)) hd
  rw [hζ.height_eq] at hu
  refine ⟨hi,hu.trans ?_⟩
  calc
    _ = 512 * ordinaryCost C K * Real.exp (-5*N/2) := by ring
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.N_ge))
      (Real.exp_le_exp.mpr (by linarith [h.N_pos])) (by positivity) (by positivity)

end RegularAt

end Pattern

end Inverse

end MMSE
