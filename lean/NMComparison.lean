import NMKernel

/-! # Comparing Gaussian exponents on both real half-lines -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Component
open Heat.Conditioning

variable {a d x y : ℝ} {b c : ℝ≥0}

lemma quad_lt (ha : 0 ≤ a) (h : b < c) : (quad b a).re < (quad c a).re := by
  rw [quad_real,quad_real,Complex.ofReal_re,Complex.ofReal_re,
    div_lt_div_iff₀ (mul_pos two_pos (stretch_pos ha b)) (mul_pos two_pos (stretch_pos ha c))]
  unfold stretch
  linarith [NNReal.coe_lt_coe.mpr h]

lemma quad_mono (ha : 0 ≤ a) (h : b ≤ c) : (quad b a).re ≤ (quad c a).re := by
  rcases h.eq_or_lt with he|hl
  · rw [he]
  exact (quad_lt ha hl).le

lemma quad_nonneg (ha : 0 ≤ a) (b : ℝ≥0) : 0 ≤ (quad b a).re := by
  rw [quad_real,Complex.ofReal_re]
  exact div_nonneg b.coe_nonneg (mul_pos two_pos (stretch_pos ha b)).le

lemma quad_gap (ha : 0 ≤ a) (b : ℝ≥0) : 2*a*(quad b a).re < 1 := by
  rw [quad_real,Complex.ofReal_re,← mul_div_assoc,
    div_lt_one (mul_pos two_pos (stretch_pos ha b))]
  unfold stretch
  linarith

lemma linear_lt (ha : 0 ≤ a) (b : ℝ≥0) (h : d*x < d*y) :
    d*(linear b x a).re < d*(linear b y a).re := by
  rw [linear_real,linear_real,Complex.ofReal_re,Complex.ofReal_re,
    ← mul_div_assoc,← mul_div_assoc]
  exact div_lt_div_of_pos_right h (stretch_pos ha b)

/-- The two coordinates of this filter vary independently. -/
def tail (a : ℝ) : Filter (ℂ × ℝ) := 𝓝 (a:ℂ) ×ˢ atTop

lemma re_tail {f : ℂ → ℂ} (h : AnalyticAt ℂ f a) :
    Tendsto (fun p : ℂ × ℝ => (f p.1).re) (tail a) (𝓝 (f a).re) :=
  (Complex.continuous_re.continuousAt.comp h.continuousAt).tendsto.comp tendsto_fst

lemma tail_pos : ∀ᶠ p in tail a, 0 < p.2 :=
  tendsto_snd.eventually (eventually_gt_atTop 0)

lemma quadratic_small (ha : 0 ≤ a) (h : b < c) (x y d T : ℝ) (hd : d^2 = 1) :
    ∀ᶠ p in tail a, (phase b x p.1 (↑(d*p.2:ℝ))).re -
      (phase c y p.1 (↑(d*p.2:ℝ))).re < T := by
  have hq := (re_tail (quad_analytic (den_pos b ha))).sub
    (re_tail (quad_analytic (den_pos c ha)))
  have hl := ((re_tail (linear_analytic (den_pos b ha) x)).sub
    (re_tail (linear_analytic (den_pos c ha) y))).const_mul d
  have hc := ((re_tail (free_analytic (den_pos b ha) x)).sub
    (re_tail (free_analytic (den_pos c ha) y))).sub_const T
  have ht : Tendsto Prod.snd (tail a) atTop := tendsto_snd
  have hs := (hq.add (hl.div_atTop ht)).add
    (hc.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp ht))
  have hh := hs.eventually_lt_const (by linarith [quad_lt ha h] :
    (quad b a).re - (quad c a).re + 0 + 0 < 0)
  filter_upwards [hh,tail_pos] with p hp hx
  simp only [Function.comp_apply] at hp
  rw [re_phase,re_phase,mul_pow,hd,one_mul]
  field_simp at hp
  linarith

lemma linear_small (ha : 0 ≤ a) (b : ℝ≥0) (h : d*x < d*y) (T : ℝ) :
    ∀ᶠ p in tail a, (phase b x p.1 (↑(d*p.2:ℝ))).re -
      (phase b y p.1 (↑(d*p.2:ℝ))).re < T := by
  have hl := ((re_tail (linear_analytic (den_pos b ha) x)).sub
    (re_tail (linear_analytic (den_pos b ha) y))).const_mul d
  have hc := ((re_tail (free_analytic (den_pos b ha) x)).sub
    (re_tail (free_analytic (den_pos b ha) y))).sub_const T
  have ht : Tendsto Prod.snd (tail a) atTop := tendsto_snd
  have hs := hl.add (hc.div_atTop ht)
  have hh := hs.eventually_lt_const (by linarith [linear_lt ha b h] :
    d*((linear b x a).re - (linear b y a).re) + 0 < 0)
  filter_upwards [hh,tail_pos] with p hp hx
  rw [re_phase,re_phase]
  field_simp at hp
  linarith

end MMSE.SamplingLaw.Component
