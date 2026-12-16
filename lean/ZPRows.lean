import ZData

/-! # Finite moment rows at a fixed radius -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Model

namespace Shell

def atom (p : ℝ → ℝ) (x : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  (p x : ℂ) * Complex.exp ((x:ℂ)*z) * (x:ℂ)^k

def blend (R : ℝ) (T : Finset ℝ) (p : ℝ → ℝ) : Track :=
  fun t z k => ∑ x ∈ T, fac ((x^2 - R^2)/2) t * atom p x z k

/-- The two signed sites at radius r, counting the origin only once. -/
def pair (p : ℝ → ℝ) (r : ℝ) : TraceRow :=
  fun z k => ∑ x ∈ ({-r,r} : Finset ℝ), atom p x z k

variable {T : Finset ℝ} {A : Model} {p : ℝ → ℝ} {R r : ℝ} {S : Set ℂ}

lemma atom_entire (p : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    Differentiable ℂ (fun z => atom p x z k) := by
  unfold atom
  fun_prop

lemma pair_entire (p : ℝ → ℝ) (r : ℝ) : EntireRow (pair p r) :=
  fun k => Differentiable.fun_sum (fun x _ => atom_entire p x k)

lemma data_eq (hR : A.R = R) (hT : A.S ⊆ T) : A.data = blend R T A.p := by
  subst R
  funext t z k
  unfold data blend moment
  rw [Finset.mul_sum]
  refine Finset.sum_subset_zero_on_sdiff hT ?_ ?_
  · intro x hx
    simp [atom, A.outside _ (Finset.mem_sdiff.mp hx).2]
  · intro x _
    unfold fac tilt atom
    simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sub]
    rw [show (x:ℂ)*z - -(t:ℂ)*(x:ℂ)^2/2 = (t:ℂ)*(x:ℂ)^2/2 + (x:ℂ)*z by ring,
      show (((x:ℂ)^2 - (A.R:ℂ)^2)/2) * t = -((A.R:ℂ)^2/2) * t + (t:ℂ)*(x:ℂ)^2/2 by ring,
      Complex.exp_add, Complex.exp_add]
    ring

lemma blend_sub (R : ℝ) (T : Finset ℝ) (p q : ℝ → ℝ) :
    blend R T p - blend R T q = blend R T (p-q) := by
  funext t z k
  simp only [Pi.sub_apply,blend,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [atom,Pi.sub_apply,Complex.ofReal_sub]
  ring

lemma blend_add (R : ℝ) (T : Finset ℝ) (p q : ℝ → ℝ) :
    blend R T p + blend R T q = blend R T (p+q) := by
  funext t z k
  simp only [Pi.add_apply,blend,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [atom,Pi.add_apply,Complex.ofReal_add]
  ring

lemma edge_eq (A : Model) : A.edge = pair A.p A.R := by
  have h : -A.R ≠ A.R := by linarith [A.pos]
  funext z k
  simp [edge,tilt,pair,Finset.sum_pair h,atom]

lemma pair_eq (hp : ∀ x, x ∉ T → p x = 0) (r : ℝ) (z : ℂ) (k : ℕ) :
    pair p r z k = ∑ x ∈ T, if x^2 = r^2 then atom p x z k else 0 := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro x hx
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hx).2
    simpa only [Finset.mem_insert,Finset.mem_singleton] using he.symm
  · intro x hx hn
    have he : x^2 = r^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr (by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      exact hx.symm)
    have hx' : x ∉ T := fun h => hn (Finset.mem_filter.mpr ⟨h,he⟩)
    simp [atom,hp x hx']

/-- The finite set of remaining sites has a positive gap in squared radius. -/
private lemma gap (T : Finset ℝ) (hbound : ∀ x, p x ≠ 0 → x^2 ≤ r^2) :
    ∃ b > 0, ∀ x ∈ T, p x ≠ 0 → x^2 ≠ r^2 → (x^2 - r^2)/2 ≤ -b := by
  let U := T.filter (fun x => p x ≠ 0 ∧ x^2 ≠ r^2)
  by_cases hU : U.Nonempty
  · obtain ⟨y,hy,hmax⟩ := U.exists_max_image (fun x => x^2) hU
    obtain ⟨_,hy₁,hy₂⟩ := Finset.mem_filter.mp hy
    have hlt := (hbound y hy₁).lt_of_ne hy₂
    refine ⟨(r^2-y^2)/2, by linarith, fun x hx hn hne => ?_⟩
    have hxy := hmax x (Finset.mem_filter.mpr ⟨hx,hn,hne⟩)
    linarith
  · exact ⟨1,one_pos,fun x hx hn hne => (hU ⟨x,Finset.mem_filter.mpr ⟨hx,hn,hne⟩⟩).elim⟩

private lemma fac_merge (R r x t : ℝ) :
    fac ((R^2-r^2)/2) t * fac ((x^2-R^2)/2) t = fac ((x^2-r^2)/2) t := by
  unfold fac
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

/-- Scaling by half the difference of squared radii isolates the sites at radius r.
The finite gap gives uniform exponential convergence on each compact set. -/
theorem tracks_pair (hs : IsCompact S) (R : ℝ)
    (hp : ∀ x, x ∉ T → p x = 0) (hbound : ∀ x, p x ≠ 0 → x^2 ≤ r^2) :
    Tracks S ((R^2-r^2)/2) (blend R T p) (pair p r) := by
  obtain ⟨b,hb,hgap⟩ := gap T hbound
  intro k
  choose C hc using fun x => hs.exists_bound_of_continuousOn
    (atom_entire p x k).continuous.continuousOn
  refine ⟨(pair_entire p r k).continuous.continuousOn,b,hb,∑ x ∈ T, C x,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  intro z hz
  rw [blend,Finset.mul_sum,pair_eq hp,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x hx => ?_))
  rw [← mul_assoc,fac_merge]
  have hc' := hc x z hz
  have hnon : 0 ≤ C x := (norm_nonneg _).trans hc'
  by_cases he : x^2 = r^2
  · simp [he,fac]
    positivity
  rw [if_neg he,sub_zero]
  by_cases hn : p x = 0
  · simp [atom,hn]
    positivity
  rw [norm_mul,fac,Complex.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul hc' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hgap x hx hn he) ht))
    (Real.exp_pos _).le hnon

end Shell

variable {S : Set ℂ}

theorem data_limit (A : Model) (hs : IsCompact S) : Tracks S 0 A.data A.edge := by
  have hb (x : ℝ) (hx : A.p x ≠ 0) : x^2 ≤ A.R^2 := by
    have h : x ∈ A.S := by_contra (fun hn => hx (A.outside x hn))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (A.bound x h) 2
  rw [Shell.edge_eq,Shell.data_eq (A := A) rfl (Finset.Subset.refl _)]
  simpa only [sub_self,zero_div] using Shell.tracks_pair hs A.R A.outside hb

end Model

end Low

end MMSE
