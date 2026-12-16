import MCenter

/-! # A Laplace representation with a common frequency variable -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def wave (a r t : ℝ) := kappa (t/a)*Real.cos (r*(t/a))
def spec (a r s t : ℝ) := Real.exp (-s*level a t)*wave a r t
def transform (a r s : ℝ) := ∫ t, spec a r s t

lemma affine_scale (ha : 0 < a) (hs : 0 < s) (f : ℝ → ℝ) (r : ℝ) :
    (∫ y, f y) = ∫ u, (2/(a*√s))*f (((2*u+r)/a)/√s) := by
  have he (u : ℝ) : (2*u+r)/a/√s = (2/(a*√s))*u+r/a/√s := by ring
  have ht := Measure.integral_comp_mul_left (fun v => f (v+r/a/√s)) (2/(a*√s))
  rw [abs_of_pos (by positivity),smul_eq_mul,integral_add_right_eq_self] at ht
  simp only [he,integral_const_mul,ht,mul_inv_cancel_left₀ (show 2/(a*√s) ≠ 0 by positivity)]

lemma scaled_loss (ha : 0 < a) (hs : 0 < s) (w r u : ℝ) :
    (2/(a*√s))*centeredLoss a w r s (((2*u+r)/a)/√s) =
    (a*w*Real.exp (-s*rate a)/π)*
      (profile u*(∫ t, heat s t*Real.cos (((2*u+r)/a)*t))) := by
  have hb : (√s*a*((2*u+r)/a/√s)-r)/2 = u := by field_simp; ring
  unfold centeredLoss
  rw [hb]
  have hh := scaled_cos hs ((2*u+r)/a)
  linear_combination (norm := (ring_nf; field_simp; ring_nf)) (2*a*w*Real.exp (-s*rate a)*profile u)*hh

lemma spec_factor (a r s t : ℝ) : spec a r s t =
    Real.exp (-s*rate a)*(heat s t*kappa (t/a)*Real.cos (r*(t/a))) := by
  unfold spec wave level heat
  rw [mul_add,mul_div_assoc',Real.exp_add]
  ring

lemma profile_transform (ha : 0 < a) (hs : 0 < s) (w r : ℝ) :
    (∫ y, centeredLoss a w r s y) = a*w*transform a r s := by
  rw [affine_scale ha hs _ r]
  simp only [scaled_loss ha hs,integral_const_mul,cos_swap hs,transform,spec_factor]
  rw [←mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne',mul_assoc]

open Edge
lemma Spaced.pair_transform (H : Spaced μ d) (hd : 0 < d) (hs : 0 < s) (e : Edge μ d) :
    pairMM s e = gap e*w e*transform (gap e) (ratio e) s := by
  rw [pairMM,←integral_add_right_eq_self _ (√s*((L e+Edge.R e)/2))]
  have hc (y : ℝ) : pair s (y+√s*((L e+Edge.R e)/2)) e =
      centeredLoss (gap e) (w e) (ratio e) s y :=
    center_pair (p_pos e H hd) (q_pos e H hd) hs.le _ _ _
  simp only [hc,profile_transform (gap_pos e) hs]

lemma wave_neg (a r t : ℝ) : wave a r (-t) = wave a r t := by
  simp [wave,neg_div,kappa_even,mul_neg]

lemma wave_cont (a r : ℝ) : Continuous (wave a r) := by
  have := kappa_cont
  unfold wave
  fun_prop

lemma wave_bound (a r t : ℝ) : |wave a r t| ≤ kappa 0 := by
  rw [wave,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (kappa_bound _)

lemma level_nonneg (a t : ℝ) : 0 ≤ level a t := by unfold level rate; positivity
lemma level_cont (a : ℝ) : Continuous (level a) := by unfold level; fun_prop
lemma level_neg (a t : ℝ) : level a (-t) = level a t := by simp [level]
lemma spec_cont (a r s : ℝ) : Continuous (spec a r s) := by
  have h := wave_cont a r
  have h' := level_cont a
  unfold spec
  fun_prop

lemma spec_bound (hs : 0 < s) (a r t : ℝ) : |spec a r s t| ≤ heat s t*kappa 0 := by
  unfold spec
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (wave_bound _ _ _) (abs_nonneg _) (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (by unfold level rate; nlinarith [mul_nonneg hs.le (sq_nonneg a)])

lemma spec_int (hs : 0 < s) (a r : ℝ) : Integrable (spec a r s) :=
  ((heat_int hs).mul_const (kappa 0)).mono' (spec_cont _ _ _).aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact spec_bound hs a r t)


end MMSE
