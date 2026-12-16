import MLogMoments
import MGaussMoments
import Mathlib.Analysis.Calculus.Taylor

/-! # A bounded quotient at the first unmatched derivative -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {ι κ : Type*} {a b c d δ s t r x y z h T C : ℝ} {m n k j : ℕ} {f g : ℝ → ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


lemma taylor_single (h : ∀ i < n, iteratedDeriv i f 0 = 0) (x : ℝ) :
    taylorWithinEval f n univ 0 x = x^n * (iteratedDeriv n f 0/n.factorial) := by
  rw [taylor_within_apply,Finset.sum_eq_single_of_mem n (by simp)]
  · rw [smul_eq_mul,sub_zero,iteratedDerivWithin_univ]
    ring
  intro i hi hin
  simp only [Finset.mem_range] at hi
  rw [iteratedDerivWithin_univ,h i (by omega),smul_zero]

def QuotientAt (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :=
  ∃ g : ℝ → ℝ, Measurable g ∧ Tendsto g (𝓝 0) (𝓝 a) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x, |g x| ≤ C) ∧ ∀ x, f x = x^n*g x

lemma peano_factor (hf : ContDiff ℝ n f) (hb : ∀ x, |f x| ≤ C)
    (h : ∀ i < n, iteratedDeriv i f 0 = 0) :
    QuotientAt f n (iteratedDeriv n f 0/n.factorial) := by
  let a := iteratedDeriv n f 0/n.factorial
  let g := fun x => (f x - x^n*a)/x^n+a
  have he (x : ℝ) : f x = x^n*g x := by
    by_cases hx : x^n = 0
    · have hh := (pow_eq_zero_iff (by rintro rfl; simp at hx : n ≠ 0)).mp hx
      rw [hx,zero_mul,hh]
      simpa using h 0 (Nat.pos_of_ne_zero (by rintro rfl; simp at hx))
    dsimp only [g]
    rw [mul_add,mul_div_cancel₀ _ hx,sub_add_cancel]
  have ht : Tendsto g (𝓝 0) (𝓝 a) := by
    have ht := (Real.taylor_tendsto convex_univ (mem_univ (0:ℝ)) hf.contDiffOn).add_const a
    simpa only [nhdsWithin_univ,sub_zero,zero_add,taylor_single h] using ht
  have hm := hf.continuous.measurable
  refine ⟨g,by unfold g; fun_prop,ht,?_,he⟩
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp
    (ht.abs.eventually (gt_mem_nhds (lt_add_one |a|)))
  refine ⟨max (|a|+1) (C/r^n),lt_of_lt_of_le (by positivity) (le_max_left _ _),fun x => ?_⟩
  rcases lt_or_ge |x| r with hx|hx
  · exact (hu (show dist x 0 < r by rwa [Real.dist_eq,sub_zero])).le.trans (le_max_left _ _)
  have hc := hb x
  rw [he,abs_mul,abs_pow] at hc
  exact le_max_of_le_right ((le_div_iff₀ (by positivity)).mpr
    ((mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hx n)
      (abs_nonneg _)).trans hc)))

lemma QuotientAt.kernel (h : QuotientAt f n c) (a : ℝ) :
    QuotientAt (weightedWave a f) n (c/2) := by
  obtain ⟨g,hg,ht,⟨B,hB,hb⟩,he⟩ := h
  let K := fun t => kappa (t/a)
  have hc : Continuous K := kappa_cont.comp (continuous_id.div_const a)
  refine ⟨fun t => K t*g t,hc.measurable.mul hg,?_,?_,fun x => ?_⟩
  · convert (hc.tendsto 0).mul ht using 2
    simp only [K,zero_div,kappa_half]
    ring
  · exact ⟨kappa 0*B,mul_pos kappa_pos hB,fun t => by
      rw [abs_mul]
      exact mul_le_mul (kappa_bound _) (hb t) (abs_nonneg _) kappa_pos.le⟩
  rw [weightedWave,he,mul_left_comm]


end MMSE
