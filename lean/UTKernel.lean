import UTSetup
import UDAnalytic

/-! # Normalized Gaussian kernels for local holomorphic windows -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace GaussianWindow

variable {L b x y j t R : ℝ} {z : ℂ} {S : Set ℝ} {n : ℕ}

def density (b x t : ℝ) := √b / √(2*π) * gk b t x

def kernel (b : ℝ) (z : ℂ) (t : ℝ) :=
  ((√b / √(2*π) : ℝ) : ℂ) * Complex.exp (-((b:ℂ)*((t:ℂ)-z)^2/2))

def cell (b j : ℝ) (z : ℂ) := ∫ t in j..(j+1), kernel b z t

lemma density_nonneg (b x t : ℝ) : 0 ≤ density b x t :=
  mul_nonneg (by positivity) (gk_pos _ _ _).le

lemma density_integrable (hb : 0 < b) (x : ℝ) : Integrable (density b x) :=
  (gk_integrable hb x).const_mul _

lemma density_integral (hb : 0 < b) (x : ℝ) : (∫ t, density b x t) = 1 := by
  unfold density
  rw [integral_const_mul,gk_integral hb]
  field_simp

lemma density_subprob (hb : 0 < b) (x : ℝ) (S : Set ℝ) :
    (∫ t in S, density b x t) ≤ 1 := by
  rw [← density_integral hb x]
  exact setIntegral_le_integral (density_integrable hb x)
    (ae_of_all _ (density_nonneg _ _))

lemma kernel_real (b x t : ℝ) : kernel b x t = (density b x t : ℂ) := by
  simp [kernel,density,gk]

lemma kernel_norm (b : ℝ) (z : ℂ) (t : ℝ) :
    ‖kernel b z t‖ =
      √b / √(2*π) * Real.exp (b/2*(z.im^2-(t-z.re)^2)) := by
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_exp]
  congr 2
  simp only [Complex.neg_re,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im, zero_mul,sub_zero,pow_two,Complex.sub_re,Complex.sub_im]
  ring


lemma kernel_continuous (b : ℝ) (z : ℂ) : Continuous (kernel b z) := by
  unfold kernel
  fun_prop

lemma cell_analytic (hb : 0 < b) (j : ℝ) (z : ℂ) : AnalyticAt ℂ (cell b j) z := by
  have he : cell b j = fun z => ∫ t in Ioc j (j+1), kernel b z t := by
    ext1 z
    exact intervalIntegral.integral_of_le (by linarith)
  rw [he]
  let M := √b / √(2*π) * Real.exp (b/2*(z.im^2+1))
  have hi : IntegrableOn (fun _ : ℝ => M) (Ioc j (j+1)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine holomorphic_integral (F:=kernel b) hi
    (fun s => (kernel_continuous b s).aestronglyMeasurable) ?_
  have hc : Continuous (fun s : ℂ => s.im^2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show z.im^2 < z.im^2 + 1 by linarith))] with s hs
  intro t
  refine ⟨by unfold kernel; fun_prop,?_⟩
  rw [kernel_norm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith [sq_nonneg (t-s.re)]) (by positivity))) (by positivity)

lemma cell_norm_le (hc : ∀ t ∈ Icc j (j+1), ‖kernel b z t‖ ≤ R) : ‖cell b j z‖ ≤ R := by
  have h : ∀ t ∈ uIoc j (j+1), ‖kernel b z t‖ ≤ R := by
    rw [uIoc_of_le (by linarith)]
    exact fun t ht => hc t (Ioc_subset_Icc_self ht)
  simpa [cell] using intervalIntegral.norm_integral_le_of_norm_le_const h

lemma cell_real (hb : 0 < b) (j x : ℝ) : ‖cell b j x‖ ≤ 1 := by
  unfold cell
  simp_rw [kernel_real]
  rw [intervalIntegral.integral_ofReal,Complex.norm_real,intervalIntegral.integral_of_le
    (by linarith),Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc
      (fun t _ => density_nonneg b x t))]
  exact density_subprob hb x _

end GaussianWindow

end Inverse

end MMSE
