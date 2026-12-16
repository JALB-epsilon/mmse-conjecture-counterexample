import SPControl

/-! # A differential algebra of functions of parameters and a Gaussian observation -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Real ContDiff Topology
namespace MMSE.Sampling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Expressions with locally exponential growth in the observation.
The bound on inversion is imposed on the reciprocal itself. -/
inductive GaussianExpr (U : Set E) : (E → ℝ → ℝ) → Prop
  | coeff {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a U) : GaussianExpr U (fun z _ => a z)
  | obs : GaussianExpr U (fun _ y => y)
  | add {f g} (hf : GaussianExpr U f) (hg : GaussianExpr U g) :
      GaussianExpr U (fun z y => f z y + g z y)
  | mul {f g} (hf : GaussianExpr U f) (hg : GaussianExpr U g) :
      GaussianExpr U (fun z y => f z y * g z y)
  | exp {f} (hf : GaussianExpr U f) (hb : ExpBound U (fun z y => Real.exp (f z y))) :
      GaussianExpr U (fun z y => Real.exp (f z y))
  | inv {f} (hf : GaussianExpr U f) (h0 : ∀ z ∈ U, ∀ y, f z y ≠ 0)
      (hb : ExpBound U (fun z y => (f z y)⁻¹)) :
      GaussianExpr U (fun z y => (f z y)⁻¹)

namespace GaussianExpr
variable {U : Set E} {f g : E → ℝ → ℝ}

lemma const (c : ℝ) : GaussianExpr U (fun _ _ => c) :=
  coeff contDiffOn_const

lemma neg (hf : GaussianExpr U f) : GaussianExpr U (fun z y => -f z y) := by
  simpa using (const (-1)).mul hf

lemma sub (hf : GaussianExpr U f) (hg : GaussianExpr U g) :
    GaussianExpr U (fun z y => f z y - g z y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sq (hf : GaussianExpr U f) : GaussianExpr U (fun z y => (f z y)^2) := by
  simpa only [pow_two] using hf.mul hf

lemma sum {ι : Type*} {a : ι → E → ℝ → ℝ} (s : Finset ι) (ha : ∀ i, GaussianExpr U (a i)) :
    GaussianExpr U (fun z y => ∑ i ∈ s, a i z y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (U:=U) 0)
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (ha i).add ih

lemma affine_exp (ho : IsOpen U) {a b : E → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    GaussianExpr U (fun z y => Real.exp (a z + b z * y)) :=
  ((coeff ha).add ((coeff hb).mul obs)).exp (ExpBound.affine_exp ho ha hb)

lemma growth (hf : GaussianExpr U f) (ho : IsOpen U) : ExpBound U f := by
  induction hf with
  | coeff ha => exact ExpBound.coeff ho ha
  | obs => exact ExpBound.coord U
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | exp _ hb _ => exact hb
  | inv _ _ hb _ => exact hb

lemma continuous (hf : GaussianExpr U f) {z : E} (hz : z ∈ U) : Continuous (f z) := by
  induction hf with
  | coeff _ => exact continuous_const
  | obs => exact continuous_id
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | exp _ _ ih => exact ih.rexp
  | inv _ h0 _ ih => exact ih.inv₀ (h0 z hz)

lemma diff (hf : GaussianExpr U f) (ho : IsOpen U) {z : E} (hz : z ∈ U) (y : ℝ) :
    DifferentiableAt ℝ (fun x => f x y) z := by
  induction hf with
  | coeff ha => exact (ha.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  | obs => exact differentiableAt_const _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | exp _ _ ih => exact ih.exp
  | inv _ h0 _ ih => exact ih.inv (h0 z hz y)

/-- Directional differentiation preserves the algebra on the open parameter domain. -/
lemma direction (hf : GaussianExpr U f) (ho : IsOpen U) (v : E) :
    ∃ g, GaussianExpr U g ∧ ∀ z ∈ U, ∀ y, fderiv ℝ (fun w => f w y) z v = g z y := by
  induction hf with
  | coeff ha =>
    have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp ha).2
    exact ⟨_, coeff (hd.clm_apply (contDiffOn_const (c:=v))), fun _ _ _ => rfl⟩
  | obs =>
    refine ⟨_,const 0,fun z _ y => ?_⟩
    simp
  | add hf hg ih jh =>
    obtain ⟨g,hg',he⟩ := ih
    obtain ⟨k,hk,hk'⟩ := jh
    refine ⟨_,hg'.add hk,fun z hz y => ?_⟩
    rw [fderiv_fun_add (hf.diff ho hz y) (hg.diff ho hz y),
      ContinuousLinearMap.add_apply,he z hz y,hk' z hz y]
  | mul hf hg ih jh =>
    obtain ⟨g,hg',he⟩ := ih
    obtain ⟨k,hk,hk'⟩ := jh
    refine ⟨_,(hf.mul hk).add (hg.mul hg'),fun z hz y => ?_⟩
    rw [fderiv_fun_mul (hf.diff ho hz y) (hg.diff ho hz y),ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,he z hz y,hk' z hz y]
    rfl
  | exp hf hb ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_,(hf.exp hb).mul hg,fun z hz y => ?_⟩
    rw [fderiv_exp (hf.diff ho hz y),ContinuousLinearMap.smul_apply,he z hz y]
    rfl
  | @inv f hf h0 hb ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_,hg.mul (hf.inv h0 hb).sq.neg,fun z hz y => ?_⟩
    change fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ (fun w => f w y)) z v = _
    rw [fderiv_comp z (differentiableAt_inv (h0 z hz y)) (hf.diff ho hz y),
      ContinuousLinearMap.comp_apply,he z hz y]
    simp only [fderiv_inv,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,inv_pow]

end GaussianExpr
end MMSE.Sampling
