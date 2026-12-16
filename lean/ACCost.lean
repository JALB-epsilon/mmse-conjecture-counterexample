import AJMoments

/-! # Tilted moments and the unnormalized conditional risk -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Spectrum

variable {p q : Triple ℝ} (A : Spectrum p) (B : Spectrum q)


open Low Low.Primitive

def moment (h : ℕ) (s z : ℂ) :=
  ∑ x ∈ A.S, ((p.w x:ℂ) * (x:ℂ)^h * Complex.exp ((-(x:ℂ)^2/2)*s)) * Complex.exp (x*z)

def ratio (s z : ℂ) := A.moment 1 s z / A.moment 0 s z

def cost (s z : ℂ) := A.moment 2 s z - A.moment 1 s z * A.ratio s z

def diff (s z : ℂ) := A.cost s z - B.cost s z

lemma analytic_moment (h : ℕ) (s z : ℂ) :
    AnalyticAt ℂ (Function.uncurry (A.moment h)) (s,z) := by
  unfold Function.uncurry moment
  refine Finset.analyticAt_fun_sum _ (fun x _ => ?_)
  exact (analyticAt_const.mul (analyticAt_const.mul analyticAt_fst).cexp).mul
    (analyticAt_const.mul analyticAt_snd).cexp

lemma moment_total : A.moment 0 0 0 = 1 := by
  simp [moment,← Complex.ofReal_sum,A.total]

lemma analytic_ratio : AnalyticAt ℂ (Function.uncurry A.ratio) (0,0) :=
  (A.analytic_moment 1 0 0).div (A.analytic_moment 0 0 0)
    (show A.moment 0 0 0 ≠ 0 by rw [A.moment_total]; exact one_ne_zero)

lemma analytic_cost : AnalyticAt ℂ (Function.uncurry A.cost) (0,0) :=
  (A.analytic_moment 2 0 0).sub ((A.analytic_moment 1 0 0).mul A.analytic_ratio)

lemma analytic_diff : AnalyticAt ℂ (Function.uncurry (A.diff B)) (0,0) :=
  A.analytic_cost.sub B.analytic_cost

lemma region : ∃ U, Region (A.diff B) U := by
  let V := {z : ℂ | AnalyticAt ℂ (Function.uncurry (A.diff B)) (0,z)}
  have ho : IsOpen V := (isOpen_analyticAt ℂ (Function.uncurry (A.diff B))).preimage
    (show Continuous (fun z : ℂ => ((0:ℂ),z)) from continuous_const.prodMk continuous_id)
  exact ⟨V,ho,A.analytic_diff B,fun _ h => h⟩

private def posterior (p : Triple ℝ) (s t x : ℝ) := p.w x * Real.exp (x*t-s*x^2/2)

private lemma posterior_pos (s t : ℝ) (x : ℝ) (hx : x ∈ A.S) :
    0 < posterior p s t x := mul_pos (A.pos x hx) (Real.exp_pos _)

private lemma moment_real (k : ℕ) (s t : ℝ) :
    A.moment k s t = ↑(∑ x ∈ A.S, posterior p s t x * x^k) := by
  rw [moment,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold posterior
  push_cast
  rw [show (x:ℂ)*t-s*(x:ℂ)^2/2 = (-(x:ℂ)^2/2)*s+(x:ℂ)*t by ring, Complex.exp_add]
  ring

private lemma cost_real (s t : ℝ) :
    A.cost s t = ↑(energy A.S (posterior p s t)) := by
  let w := posterior p s t
  have hp : 0 < ∑ x ∈ A.S, w x := Finset.sum_pos (A.posterior_pos s t) A.nonempty
  have he : energy A.S w =
      (∑ x ∈ A.S, w x * x^2) - (∑ x ∈ A.S, w x * x)^2 / (∑ x ∈ A.S, w x) := by
    rw [energy,at_formula,center]
    field_simp
    ring
  rw [cost,ratio,moment_real,moment_real,moment_real,he]
  simp only [w,pow_zero,pow_one,mul_one]
  push_cast
  ring

private lemma kernel_scaled {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    K s x y = density y * Real.exp (x*(√s*y)-s*x^2/2) := by
  rw [K_eq,density,mul_assoc,← Real.exp_add]
  congr 2
  linear_combination -x^2/2 * Real.sq_sqrt hs

private lemma risk_scaled {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    blockRisk A.S p.w s y = density y * energy A.S (posterior p s (√s*y)) := by
  apply energy_scale (A.posterior_pos s (√s*y)) (density_pos y)
  intro x _
  rw [scores,posterior,kernel_scaled hs]
  ring

private lemma gauss_scaled {s : ℝ} (hs : 0 < s) (y : ℝ) :
    gauss s ↑(√s*y) = ↑(Real.exp (-y^2/2)) := by
  have h : -((√s*y)^2)/(2*s) = -y^2/2 := by
    rw [mul_pow,Real.sq_sqrt hs.le]
    field_simp
  rw [←h,gauss,Complex.ofReal_exp]
  push_cast
  rfl

lemma cost_scaled {s : ℝ} (hs : 0 < s) (y : ℝ) :
    gauss s ↑(√s*y) * A.cost s ↑(√s*y) = ↑(√(2*π)*blockRisk A.S p.w s y) := by
  rw [gauss_scaled hs,cost_real,←Complex.ofReal_mul,risk_scaled A hs.le,density]
  congr 1
  have h : 0 < √(2*π) := by positivity
  field_simp


end Spectrum

end Three

end MMSE
