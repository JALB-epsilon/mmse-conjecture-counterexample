import SPIntegral

/-! # Smoothness of finite Gaussian risk, including coincident input sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Real ContDiff Topology
namespace MMSE.Sampling

variable {ι : Type*} [Fintype ι]

private def response (a b x : ι → ℝ) (y : ℝ) : ℝ :=
  (∑ i, Real.exp (a i + b i * y) * (x i)^2) -
  (∑ i, Real.exp (a i + b i * y) * x i)^2 / (∑ i, Real.exp (a i + b i * y))

private lemma density_ratio {w : ℝ} (hw : 0 < w) (x s y : ℝ) :
    w * K s x y = gaussianPDFReal 0 1 y *
      Real.exp ((Real.log w - (√s*x)^2/2) + √s*x*y) := by
  rw [K_eq]
  have h0 : gaussianPDFReal 0 1 y = (√(2*π))⁻¹ * Real.exp (-y^2/2) := by
    simp [gaussianPDFReal]
  rw [h0]
  have he : Real.exp (-(y-√s*x)^2/2) * w =
      Real.exp (-y^2/2) * Real.exp ((Real.log w - (√s*x)^2/2) + √s*x*y) := by
    rw [← Real.exp_add, show -y^2/2 + (Real.log w - (√s*x)^2/2 + √s*x*y) =
      -(y-√s*x)^2/2 + Real.log w by ring, Real.exp_add,Real.exp_log hw]
  rw [mul_assoc (√(2*π))⁻¹ (Real.exp (-y^2/2)),← he]
  ring

private lemma factor_ratio (a b c : ℝ) : (a*b)^2 / (a*c) = a * (b^2 / c) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [mul_pow,pow_two a,mul_assoc,mul_div_mul_left _ _ ha,mul_div_assoc]

private lemma eval_as_integral (w x : ι → ℝ) (hw : ∀ i, 0 < w i) (s : ℝ) :
    eval w x s = ∫ y, response (fun i => Real.log (w i) - (√s*x i)^2/2)
      (fun i => √s*x i) x y ∂noise := by
  rw [eval,integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [response,smul_eq_mul,density_ratio (hw _),mul_assoc,← Finset.mul_sum]
  rw [factor_ratio,mul_sub]

variable [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma response_expr {U : Set E} (ho : IsOpen U) {a b x : ι → E → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    (hx : ∀ i, ContDiffOn ℝ ∞ (x i) U) :
    GaussianExpr U (fun z => response (fun i => a i z) (fun i => b i z) (fun i => x i z)) := by
  let f (i : ι) (z : E) (y : ℝ) := Real.exp (a i z + b i z * y)
  have hf (i : ι) : GaussianExpr U (f i) := GaussianExpr.affine_exp ho (ha i) (hb i)
  have hf0 (i : ι) (z : E) (y : ℝ) : 0 < f i z y := Real.exp_pos _
  have hp (z : E) (y : ℝ) : 0 < ∑ i, f i z y :=
    Finset.sum_pos (fun i _ => hf0 i z y) Finset.univ_nonempty
  have hi : GaussianExpr U (fun z y => (∑ i, f i z y)⁻¹) := by
    refine (GaussianExpr.sum _ hf).inv (fun z _ y => (hp z y).ne') ?_
    let i := Classical.arbitrary ι
    refine (ExpBound.affine_exp ho (ha i).neg (hb i).neg).mono ho ?_
    intro z _ y
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp z y)),Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),neg_mul,← neg_add,Real.exp_neg]
    exact inv_anti₀ (hf0 i z y)
      (Finset.single_le_sum (f:=fun j => f j z y) (fun j _ => (hf0 j z y).le) (Finset.mem_univ i))
  have h1 := GaussianExpr.sum Finset.univ (fun i => (hf i).mul (GaussianExpr.coeff (hx i)))
  have h2 := GaussianExpr.sum Finset.univ (fun i => (hf i).mul (GaussianExpr.coeff (hx i)).sq)
  simpa only [response,div_eq_mul_inv,f] using h2.sub (h1.sq.mul hi)

/-- Joint smoothness on an open parameter domain with positive weights and SNR. -/
theorem eval_joint [FiniteDimensional ℝ E] {U : Set E} (ho : IsOpen U)
    (w x : ι → E → ℝ) (s : E → ℝ)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (hx : ∀ i, ContDiffOn ℝ ∞ (x i) U)
    (hs : ContDiffOn ℝ ∞ s U) (hp : ∀ z ∈ U, ∀ i, 0 < w i z) (ht : ∀ z ∈ U, 0 < s z) :
    ContDiffOn ℝ ∞ (fun z => eval (fun i => w i z) (fun i => x i z) (s z)) U := by
  have hb (i : ι) : ContDiffOn ℝ ∞ (fun z => √(s z) * x i z) U :=
    (hs.sqrt (fun z hz => (ht z hz).ne')).mul (hx i)
  have ha (i : ι) : ContDiffOn ℝ ∞ (fun z => Real.log (w i z) - (√(s z)*x i z)^2/2) U :=
    ((hw i).log (fun z hz => (hp z hz i).ne')).sub (((hb i).pow 2).div_const 2)
  exact ((response_expr ho ha hb hx).integral_smooth ho).congr
    fun z hz => eval_as_integral _ _ (hp z hz) _

private lemma partial_smooth {U : Set (E × ℝ)} (ho : IsOpen U) {f : E × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => iteratedDeriv n (fun s => f (z.1,s)) z.2) U := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let g := fun z : E × ℝ => iteratedDeriv n (fun s => f (z.1,s)) z.2
    have hg : ContDiffOn ℝ ∞ g U := ih
    have hd := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hg
    refine (hd.2.clm_apply (contDiffOn_const (c:=((0:E),(1:ℝ))))).congr ?_
    rintro ⟨p,s⟩ hz
    rw [iteratedDeriv_succ]
    have ht : HasDerivAt (fun t => (p,t)) ((0:E),(1:ℝ)) s :=
      (hasDerivAt_const s p).prodMk (hasDerivAt_id' s)
    have h := (hd.1.differentiableAt (ho.mem_nhds hz)).hasFDerivAt
    exact (h.comp_hasDerivAt s ht).deriv

/-- Every SNR derivative varies continuously differentiably in the site parameters and SNR. -/
theorem eval_smooth [FiniteDimensional ℝ E] {p : E} {s : ℝ} (w x : ι → E → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (hp : ∀ i, 0 < w i p) (hs : 0 < s) (n : ℕ) :
    ContDiffAt ℝ 1 (fun z : E × ℝ =>
      iteratedDeriv n (eval (fun i => w i z.1) (fun i => x i z.1)) z.2) (p,s) := by
  let U : Set (E × ℝ) := {z | 0 < z.2} ∩ ⋂ i, {z | 0 < w i z.1}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((hw i).continuous.comp continuous_fst))
  have hz : (p,s) ∈ U := ⟨hs,mem_iInter.mpr hp⟩
  have h := eval_joint ho (fun i z => w i z.1) (fun i z => x i z.1) Prod.snd
    (fun i => ((hw i).comp contDiff_fst).contDiffOn)
    (fun i => ((hx i).comp contDiff_fst).contDiffOn)
    contDiffOn_snd (fun _ h i => mem_iInter.mp h.2 i) (fun _ h => h.1)
  exact ((partial_smooth ho h n).contDiffAt (ho.mem_nhds hz)).of_le (by simp)

end MMSE.Sampling
