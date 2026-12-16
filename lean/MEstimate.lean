import MGuard

/-! # A uniform exponential bound for all separated inputs -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

lemma density_tail (hs : 1 ≤ s) (hd : 0 < d) (hz : √s*d/2 ≤ z)
    (hb : s*a^2 ≤ 4*z^2) :
    density z*a^2 ≤ Real.exp (-s*(d^2/8))*tail d (z-√s*d/2) := by
  have hs' : 0 < s := by linarith
  have ht : (√s*d/2)^2 = s*(d^2/4) := by rw [div_pow,mul_pow,Real.sq_sqrt hs'.le];ring
  have h1 : -(z^2)/2 ≤ -s*(d^2/8)+ -((z-√s*d/2)^2)/2 := by
    have ha := mul_nonneg (show 0 ≤ √s*d/2 by positivity) (sub_nonneg.mpr hz)
    linarith
  have h2 : a^2 ≤ 8*(z-√s*d/2)^2 + 2*d^2 := by
    apply le_of_mul_le_mul_left _ hs'
    have he := mul_le_mul_of_nonneg_right hs (sq_nonneg (z-√s*d/2))
    linarith [sq_nonneg (z-√s*d)]
  have h3 : density z ≤ Real.exp (-s*(d^2/8))*density (z-√s*d/2) := by
    unfold density
    rw [mul_left_comm,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by positivity)
  rw [tail,←mul_assoc]
  exact mul_le_mul h3 h2 (sq_nonneg _) (mul_pos (Real.exp_pos _) (density_pos _)).le

lemma guard_point (hs : 1 ≤ s) (hd : 0 < d) (hz : √s*d/2 ≤ |y-√s*x|)
    (hb : √s*|x-v| ≤ 2*|y-√s*x|) :
    K s x y*(x-v)^2 ≤ guard d s (x,y) := by
  let z := y-√s*x
  have h0 : 0 < s := by linarith
  have hh : s*(x-v)^2 ≤ 4*|z|^2 := by
    have hv := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow,Real.sq_sqrt h0.le,sq_abs,mul_pow] at hv
    unfold z
    linarith
  have ht := density_tail hs hd hz hh
  rw [K_eq,guard]
  change density z*(x-v)^2 ≤ Real.exp (-s*(d^2/8))*(tail d (z-√s*d/2)+tail d (z+√s*d/2))
  change density |z| *(x-v)^2 ≤ Real.exp (-s*(d^2/8))*tail d (|z|-√s*d/2) at ht
  rcases le_total 0 z with hv|hv
  · rw [abs_of_nonneg hv] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tail_nonneg _ _))
      (Real.exp_pos _).le)
  rw [abs_of_nonpos hv,density_even,show -z-√s*d/2 = -(z+√s*d/2) by ring,tail_even] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (tail_nonneg _ _))
    (Real.exp_pos _).le)

omit [IsProbabilityMeasure μ] in
lemma Spaced.dist (H : Spaced μ d) (hx : x ∈ μ.support) (hv : v ∈ μ.support) (hne : x ≠ v) :
    d ≤ |x-v| := by
  rcases hne.lt_or_gt with hl|hl
  · rw [abs_sub_comm]; exact (H _ hx _ hv hl).trans (le_abs_self _)
  exact (H _ hv _ hx hl).trans (le_abs_self _)

omit [IsProbabilityMeasure μ] in
lemma Spaced.decode (H : Spaced μ d) (hd : 0 < d) (hs : 1 ≤ s) (y : ℝ) :
    ∃ v : ℝ, ∀ x ∈ μ.support, K s x y*(x-v)^2 ≤ guard d s (x,y) := by
  have ha := Real.sqrt_nonneg s
  have hh (x v : ℝ) : √s*|x-v| ≤ |y-√s*x|+|y-√s*v| := by
    rw [show √s*|x-v| = |√s*x-√s*v| by rw [←mul_sub,abs_mul,abs_of_nonneg ha]]
    exact (abs_sub_le _ y _).trans_eq (by rw [abs_sub_comm (√s*x)])
  by_cases he : ∃ v ∈ μ.support, |y-√s*v| < √s*d/2
  · obtain ⟨v,hv,hv'⟩ := he
    refine ⟨v,fun x hx => ?_⟩
    by_cases hne : x = v
    · rw [hne,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact guard_nonneg _ _ _
    have hz := mul_le_mul_of_nonneg_left (H.dist hx hv hne) ha
    exact guard_point hs hd (by linarith [hh x v]) (by linarith [hh x v])
  push Not at he
  have hp : 0 < √s := by positivity
  refine ⟨y/√s,fun x hx => guard_point hs hd (he _ hx) ?_⟩
  have ht := hh x (y/√s)
  rw [mul_div_cancel₀ _ hp.ne',sub_self,abs_zero] at ht
  linarith [abs_nonneg (y-√s*x)]

theorem Spaced.upper (H : Spaced μ d) (hi : Integrable (fun x : ℝ => x^2) μ)
    (hd : 0 < d) (hs : 1 ≤ s) :
    mmse μ s ≤ tailMass d*Real.exp (-s*(d^2/8)) := by
  obtain ⟨hj,he⟩ := guard_integral μ d s
  exact (upper_integral hi s hj (H.decode hd hs)).trans_eq he


end MMSE
