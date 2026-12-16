import NMBase
import VHChannel
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Unnormalized moments of a Gaussian mixture -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw
open Heat.Conditioning

namespace Component

def den (b : ℝ≥0) (s : ℂ) := 1+s*(b:ℝ)
def quad (b : ℝ≥0) (s : ℂ) := ((b:ℝ):ℂ) / (2*den b s)
def linear (b : ℝ≥0) (x : ℝ) (s : ℂ) := (x:ℂ) / den b s
def free (b : ℝ≥0) (x : ℝ) (s : ℂ) :=
  -Complex.log (den b s)/2 - s*(x:ℂ)^2/(2*den b s)
def phase (b : ℝ≥0) (x : ℝ) (s z : ℂ) :=
  quad b s * z^2 + linear b x s * z + free b x s
def part (b : ℝ≥0) (x : ℝ) (s z : ℂ) := Complex.exp (phase b x s z)
def mean (b : ℝ≥0) (x : ℝ) (s z : ℂ) :=
  2*quad b s*z + linear b x s

variable {a : ℝ} {b : ℝ≥0} {s : ℂ}

lemma den_real (b : ℝ≥0) (a : ℝ) : den b a = (stretch a b : ℂ) := by
  rw [den,stretch,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]

lemma den_pos (b : ℝ≥0) (ha : 0 ≤ a) : 0 < (den b a).re := by
  rw [den_real,Complex.ofReal_re]
  exact stretch_pos ha b

lemma quad_real (b : ℝ≥0) (a : ℝ) :
    quad b a = ((b:ℝ)/(2*stretch a b) : ℝ) := by
  rw [quad,den_real]
  push_cast
  rfl

lemma linear_real (b : ℝ≥0) (x a : ℝ) :
    linear b x a = ((x/stretch a b : ℝ) : ℂ) := by
  rw [linear,den_real,Complex.ofReal_div]

lemma free_real (b : ℝ≥0) (x : ℝ) (ha : 0 ≤ a) :
    free b x a = ((-Real.log (stretch a b)/2 - a*x^2/(2*stretch a b) : ℝ) : ℂ) := by
  rw [free,den_real]
  push_cast
  rw [Complex.ofReal_log (stretch_pos ha b).le]

lemma re_phase (b : ℝ≥0) (x : ℝ) (s : ℂ) (z : ℝ) :
    (phase b x s z).re =
      (quad b s).re * z^2 + (linear b x s).re * z + (free b x s).re := by
  rw [phase,← Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma den_nz (h : 0 < (den b s).re) : den b s ≠ 0 := by
  intro he; simp [he] at h

lemma den_analytic (b : ℝ≥0) (s : ℂ) : AnalyticAt ℂ (den b) s :=
  analyticAt_const.add (analyticAt_id.mul analyticAt_const)

lemma quad_analytic (h : 0 < (den b s).re) : AnalyticAt ℂ (quad b) s :=
  analyticAt_const.div (analyticAt_const.mul (den_analytic b s))
    (mul_ne_zero (by norm_num) (den_nz h))

lemma linear_analytic (h : 0 < (den b s).re) (x : ℝ) : AnalyticAt ℂ (linear b x) s :=
  analyticAt_const.div (den_analytic b s) (den_nz h)

lemma free_analytic (h : 0 < (den b s).re) (x : ℝ) : AnalyticAt ℂ (free b x) s :=
  ((((den_analytic b s).clog (Complex.mem_slitPlane_iff.mpr (.inl h))).neg).div
    analyticAt_const (by norm_num)).sub
      ((analyticAt_id.mul analyticAt_const).div (analyticAt_const.mul (den_analytic b s))
        (mul_ne_zero (by norm_num) (den_nz h)))

lemma part_analytic (h : 0 < (den b s).re) (x : ℝ) (z : ℂ) :
    AnalyticAt ℂ (Function.uncurry (part b x)) (s,z) := by
  have h₁ := (quad_analytic h).comp (x:=(s,z)) analyticAt_fst
  have h₂ := (linear_analytic h x).comp (x:=(s,z)) analyticAt_fst
  have h₃ := (free_analytic h x).comp (x:=(s,z)) analyticAt_fst
  exact (((h₁.mul (analyticAt_snd.pow 2)).add (h₂.mul analyticAt_snd)).add h₃).cexp

lemma mean_analytic (h : 0 < (den b s).re) (x : ℝ) (z : ℂ) :
    AnalyticAt ℂ (Function.uncurry (mean b x)) (s,z) := by
  have h₁ := (quad_analytic h).comp (x:=(s,z)) analyticAt_fst
  have h₂ := (linear_analytic h x).comp (x:=(s,z)) analyticAt_fst
  exact ((analyticAt_const.mul h₁).mul analyticAt_snd).add h₂

end Component

namespace Mix
open Component

variable {n : ℕ} (A : Mix n)

def atom (s z : ℂ) (i : Fin n) := (A.w i : ℂ) * part (A.b i) (A.x i) s z

def likelihood (s z : ℂ) := ∑ i, A.atom s z i

def first (s z : ℂ) := ∑ i, A.atom s z i * mean (A.b i) (A.x i) s z

def moment2 (s z : ℂ) :=
  ∑ i, A.atom s z i * (2*quad (A.b i) s + mean (A.b i) (A.x i) s z ^ 2)

def Q (s z : ℂ) := A.moment2 s z - (A.first s z)^2/A.likelihood s z

lemma Q_analytic {s z : ℂ} (h : ∀ i, 0 < (den (A.b i) s).re)
    (hn : A.likelihood s z ≠ 0) : AnalyticAt ℂ (Function.uncurry A.Q) (s,z) := by
  have ha (i : Fin n) : AnalyticAt ℂ (fun p : ℂ × ℂ => A.atom p.1 p.2 i) (s,z) :=
    analyticAt_const.mul (part_analytic (h i) _ _)
  have h₀ : AnalyticAt ℂ (Function.uncurry A.likelihood) (s,z) :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ => ha i
  have h₁ : AnalyticAt ℂ (Function.uncurry A.first) (s,z) :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ => (ha i).mul (mean_analytic (h i) (A.x i) z)
  have hq (i : Fin n) : AnalyticAt ℂ (fun p : ℂ × ℂ => quad (A.b i) p.1) (s,z) :=
    (quad_analytic (h i)).comp (x:=(s,z)) (g:=quad (A.b i)) (f:=Prod.fst) analyticAt_fst
  have h₂ : AnalyticAt ℂ (Function.uncurry A.moment2) (s,z) :=
    Finset.analyticAt_fun_sum Finset.univ fun i _ => (ha i).mul
      (((analyticAt_const (v:=(2:ℂ))).mul (hq i)).add
        ((mean_analytic (h i) (A.x i) z).pow 2))
  exact h₂.sub ((h₁.pow 2).div h₀ hn)

end Mix

end MMSE.SamplingLaw
