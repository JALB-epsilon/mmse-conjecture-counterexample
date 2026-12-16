import SPSetup
import HUniform

/-! # Finite coordinate models of the MMSE response -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Sampling

variable {n m k D : ℕ} {ι : Type*} [Fintype ι] {w x : ι → ℝ}
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def prior (w x : ι → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

lemma prior_integral (hw : ∀ i, 0 < w i) (f : ℝ → ℝ) :
    (∫ t, f t ∂prior w x) = ∑ i, w i * f (x i) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable f (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [prior,integral_finset_sum_measure hi]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i).le,smul_eq_mul]

lemma prior_prob (hw : ∀ i, 0 < w i) (h : ∑ i, w i = 1) (x : ι → ℝ) :
    IsProbabilityMeasure (prior w x) := by
  constructor
  simp only [prior,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => (hw i).le),h,ENNReal.ofReal_one]

lemma prior_finite (w x : ι → ℝ) : (prior w x).support.Finite := by
  have h := Set.finite_range x
  refine h.subset (Measure.support_subset_of_isClosed h.isClosed ?_)
  change prior w x (range x)ᶜ = 0
  rw [prior,Measure.finset_sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Measure.smul_apply,Measure.dirac_apply,indicator_of_notMem
      (show x i ∉ (range x)ᶜ from fun hn => hn (mem_range_self i)),smul_zero]

lemma eval_eq [Nonempty ι] (hw : ∀ i, 0 < w i) (x : ι → ℝ) :
    eval w x = mmse (prior w x) := by
  funext s
  rw [eval,mmse]
  apply integral_congr_ae
  filter_upwards with y
  rw [risk,cost,average,prior_integral hw,prior_integral hw,prior_integral hw]
  let c := (∑ i, w i * K s (x i) y * x i) / (∑ i, w i * K s (x i) y)
  have h0 : 0 < ∑ i, w i * K s (x i) y :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (K_pos _ _ _)) Finset.univ_nonempty
  have he : (∑ i, w i * (K s (x i) y * (x i - c)^2)) =
      (∑ i, w i * K s (x i) y * x i ^ 2)
      - 2 * (∑ i, w i * K s (x i) y * x i) * c + (∑ i, w i * K s (x i) y)*c^2 := by
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib,
      ←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  dsimp only [c] at he
  simp only [←mul_assoc] at he ⊢
  rw [he]
  field_simp
  ring

lemma eval_analytic [Nonempty ι] (hw : ∀ i, 0 < w i) (ht : ∑ i, w i = 1) (x : ι → ℝ)
    {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ (eval w x) s := by
  haveI := prior_prob hw ht x
  rw [eval_eq hw]
  exact finite_analytic (prior_finite _ _) hs

/-- An indexed list with the first site at zero. Repeated sites are allowed. -/
def Represents (n : ℕ) (μ : Measure ℝ) : Prop :=
  ∃ w x : Fin (n+1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ x 0 = 0 ∧ eval w x = mmse μ

lemma by_sites {S : Finset ℝ} (h : μ.support = ↑S) (hn : S.card = n+1) :
    Represents n μ := by
  let e : Fin (n+1) ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hn)).symm
  let z : ℝ := (e 0).val
  let w (i : Fin (n+1)) := mass μ (e i).val
  let f := motion (-z) 1
  let v := fun y => mass μ (y+z)
  have hi : Function.Injective f := motion_injective (-z) (c:=1) (Or.inl rfl)
  have hm (x : ℝ) : v (f x) = mass μ x := by
    unfold v f motion
    rw [one_mul,neg_add_cancel_comm]
  have hw (i : Fin (n+1)) : 0 < w i := finite_mass h _ (e i).property
  have hsum {G : Type} [AddCommMonoid G] (g : ℝ → G) :
      ∑ i, g (e i).val = ∑ x ∈ S, g x := by
    rw [e.sum_comp (fun i => g i.val),Finset.univ_eq_attach,Finset.sum_attach]
  have hv : ∀ x ∈ S.image f, 0 < v x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [hm];exact finite_mass h _ hy
  have ht : ∑ x ∈ S.image f, v x = 1 := by
    rw [Finset.sum_image hi.injOn]
    simp only [hm,full_mass h]
  have hu : prior w (fun i => f (e i).val) = atomic (S.image f) v := by
    rw [prior,atomic,Finset.sum_image hi.injOn]
    simp only [hm]
    exact hsum (fun x => ENNReal.ofReal (mass μ x) • Measure.dirac (f x))
  refine ⟨w,fun i => f (e i).val,hw,(hsum (mass μ)).trans (full_mass h),?_,?_⟩
  · simp [f,motion,z]
  rw [eval_eq hw,hu]
  funext s
  rw [atomic_mmse hv ht,mmse_block (finite_second (h ▸ S.finite_toSet)) h (finite_mass h)]
  exact block_motion (finite_mass h) (Or.inl rfl) (fun x _ => hm x) _

omit [IsProbabilityMeasure μ] in
lemma Represents.more (h : Represents n μ) : Represents (n+1) μ := by
  obtain ⟨w,x,hw,ht,hx,he⟩ := h
  let v : Fin (n+1) → ℝ := Fin.cons (α:=fun _ => ℝ) (w 0/2) (fun i => w i.succ)
  let u : Fin (n+2) → ℝ := Fin.cons (α:=fun _ => ℝ) (w 0/2) v
  let y : Fin (n+2) → ℝ := Fin.cons (α:=fun _ => ℝ) (x 0) x
  have hu : ∀ i, 0 < u i := by
    intro i
    refine Fin.cases (by simpa [u] using half_pos (hw 0)) (fun j => ?_) i
    simp only [u,Fin.cons_succ]
    refine Fin.cases (by simpa [v] using half_pos (hw 0)) (fun l => ?_) j
    simpa only [v,Fin.cons_succ] using hw l.succ
  have hh (g : ℝ → ℝ) : ∑ i, u i * g (y i) = ∑ i, w i * g (x i) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ
      (fun i : Fin (n+1) => w i * g (x i))]
    simp only [u,y,v,Fin.cons_succ,Fin.cons_zero]
    ring
  refine ⟨u,y,hu,by simpa [ht] using hh (fun _ => 1),by simp [y,hx],?_⟩
  rw [←he]
  funext s
  apply integral_congr_ae
  filter_upwards with z
  have h₀ := hh (fun b => K s b z)
  have h₁ := hh (fun b => K s b z * b)
  have h₂ := hh (fun b => K s b z * b^2)
  simp only [← mul_assoc] at h₁ h₂
  rw [h₀,h₁,h₂]
lemma represent (hf : μ.support.Finite) (hn : μ.support.ncard ≤ n+1) : Represents n μ := by
  let S := hf.toFinset
  have hs : μ.support = ↑S := hf.coe_toFinset.symm
  have hp : 0 < S.card := Finset.card_pos.mpr (support_ne hs)
  have he : μ.support.ncard = S.card := Set.ncard_eq_toFinset_card μ.support hf
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h := by_sites hs hj
  have hh : j ≤ n := by omega
  clear hn
  induction n,hh using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih.more
end Sampling

end MMSE
