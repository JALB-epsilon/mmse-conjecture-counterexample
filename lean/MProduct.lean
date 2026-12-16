import MInterior

/-! # Interaction bounds determined by an interior site -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r P Q W : ℝ}
  {m n i j k : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}


lemma Inside.product_bound (H : Inside S w l r) (hx : x ∈ S) :
    diff S w l r ≤ (r-l)^2*(w l*w r/w x) := by
  have hs : S.Nonempty := ⟨x,hx⟩
  have ha := center_gt H.hw hs H.hl
  have hb := center_lt H.hw hs H.hr
  have hp := H.hp
  have hq := H.hq
  have hv := Finset.sum_pos H.hw hs
  have he := Finset.single_le_sum (f:=w) (fun i hi => (H.hw i hi).le) hx
  rw [H.collapse hs,mul_comm ((r-l)^2)]
  refine (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hv.le)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (H.hw _ hx) he) (sq_nonneg _))
  have hz := interaction_bound (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hb.le)
    (div_nonneg hp.le hv.le) (div_nonneg hq.le hv.le)
  rw [show center S w-l+(r-center S w) = r-l by ring] at hz
  exact (le_abs_self _).trans hz

lemma kernel_product_shift (hs : 0 ≤ s) (l x r y : ℝ) :
    K s l y*K s r y/K s x y =
      Real.exp (-s*((x-l)*(r-x)))*K s (l+r-x) y := by
  rw [div_eq_iff (K_pos _ _ _).ne',K_eq,K_eq,K_eq,K_eq,
    mul_mul_mul_comm (√(2*π))⁻¹,←Real.exp_add]
  have he : -(y-√s*l)^2/2+-(y-√s*r)^2/2 =
      -s*((x-l)*(r-x))+(-(y-√s*(l+r-x))^2/2)+-(y-√s*x)^2/2 := by
    linear_combination -(x-l)*(r-x)*(Real.sq_sqrt hs)
  rw [he,Real.exp_add,Real.exp_add]
  ring

lemma score_product (hs : 0 ≤ s) (w : ℝ → ℝ) (l x r y : ℝ) :
    scores w s y l*scores w s y r/scores w s y x =
      (w l*w r/w x)*Real.exp (-s*((x-l)*(r-x)))*K s (l+r-x) y := by
  rw [mul_assoc (w l*w r/w x),←kernel_product_shift hs]
  unfold scores
  ring

lemma Inside.faster (H : Inside S w l r) (hx : x ∈ S) (hs : 0 ≤ s) :
    increment S w l r s ≤ (r-l)^2*(w l*w r/w x)*Real.exp (-s*((x-l)*(r-x))) := by
  let C := (r-l)^2*(w l*w r/w x)*Real.exp (-s*((x-l)*(r-x)))
  rw [←H.diff_integral]
  refine (integral_mono (H.diff_integrable s)
    ((K_int s (l+r-x)).const_mul C) (fun y => ?_)).trans_eq ?_
  · refine ((H.scored s y).product_bound hx).trans_eq ?_
    rw [score_product hs]
    unfold C
    ring
  rw [integral_const_mul,K_integral,mul_one]

def scaledScore (w : ℝ → ℝ) (x y z t s : ℝ) :=
  scores w s (t+√s*z) y/scores w s (t+√s*z) x

lemma scaledScore_eq (s : ℝ) (w : ℝ → ℝ) (x y z t : ℝ) :
    scaledScore w x y z t s =
      w y/w x*Real.exp (√s*(√s*((y-x)*(z-(y+x)/2))+(y-x)*t)) := by
  rw [scaledScore,scores,scores,K_eq,K_eq,mul_comm (w y),mul_comm (w x),
    mul_div_mul_comm,mul_div_mul_left _ _ (by positivity),←Real.exp_sub,mul_comm]
  congr 2
  ring

lemma scaledScore_limit (h : (y-x)*(z-(y+x)/2) < 0) (w : ℝ → ℝ) (t : ℝ) :
    Tendsto (scaledScore w x y z t) atTop (𝓝 0) := by
  have hv := tendsto_atBot_add_const_right _ ((y-x)*t)
    (Real.tendsto_sqrt_atTop.atTop_mul_const_of_neg h)
  have hh := (Real.tendsto_exp_atBot.comp
    (Real.tendsto_sqrt_atTop.atTop_mul_atBot₀ hv)).const_mul (w y/w x)
  rw [mul_zero] at hh
  exact hh.congr' (Eventually.of_forall fun s => (scaledScore_eq s _ _ _ _ _).symm)


end MMSE
