import MConvex

/-! # Equal-mass chains at the recovered gap -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d δ a b h t u : ℝ} {n m i j k : ℕ}

def starts (μ : Measure ℝ) (d : ℝ) : Set ℝ :=
  {x | x ∈ μ.support ∧ x-d ∉ μ.support}
abbrev Start (μ : Measure ℝ) (d : ℝ) := ↥(starts μ d)
def narrow (μ : Measure ℝ) (d δ r : ℝ) :=
  (∀ e : Edge μ δ, Edge.gap e = d) ∧ (∀ e : Edge μ δ, |Edge.ratio e| = |r|)

structure Runs (μ : Measure ℝ) (d δ : ℝ) : Prop where
  sep : Spaced μ d
  pos : 0 < d
  cut : 0 < δ
  le : δ ≤ d
  short : d < 2*δ
  labels : narrow μ d δ 0

namespace Runs
open Edge
variable (J : Runs μ d δ)
include J

omit [IsProbabilityMeasure μ] in
lemma weak : Spaced μ δ :=
  fun _ hx _ hy h => J.le.trans (J.sep _ hx _ hy h)

lemma equal (e : Edge μ δ) : p e = q e := by
  have hz := (J.labels.2 e)
  rw [abs_zero,abs_eq_zero] at hz
  obtain ⟨hp,hq⟩ := edge_masses J.cut J.weak e
  rw [hp,hq,hz]
  simp

lemma geom (e : Edge μ δ) : w e = q e := by
  rw [w,J.equal,←pow_two,Real.sqrt_sq (q_pos e J.weak J.cut).le]

lemma step (hx : x ∈ μ.support) (hy : y ∈ μ.support) (he : y-x = d ∨ y-x = -d) :
    mass μ y = mass μ x := by
  have hd := J.pos
  have hcut := J.short
  rcases he with he|he
  · exact (J.equal ⟨(x,y),hx,hy,by dsimp;linarith,by dsimp;linarith⟩).symm
  exact J.equal ⟨(y,x),hy,hx,by dsimp;linarith,by dsimp;linarith⟩

lemma no_ray (hx : x ∈ μ.support) (ht : t = d ∨ t = -d) :
    ∃ k : ℕ, x+k*t ∉ μ.support := by
  by_contra! ha
  have hm (k : ℕ) : mass μ (x+k*t) = mass μ x := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (J.step (ha k) (ha (k+1)) ?_).trans ih
      rw [Nat.cast_succ]
      rcases ht with ht|ht
      · exact Or.inl (by rw [ht];ring)
      exact Or.inr (by rw [ht];ring)
  have h0 : t ≠ 0 := by rcases ht with rfl|ht <;> linarith [J.pos]
  have hi : Function.Injective (fun k : ℕ => x+k*t) := by
    intro i j h
    exact_mod_cast mul_right_cancel₀ h0 (add_left_cancel h)
  have hh : Summable (fun _ : ℕ => mass μ x) := (J.sep.masses J.pos).summable.comp_injective hi
    |>.congr hm
  exact (J.sep.positive J.pos hx).ne' ((summable_const_iff _).mp hh)

omit [IsProbabilityMeasure μ] in
lemma countable : Countable (Start μ d) :=
  ((J.sep.countable J.pos).mono (show starts μ d ⊆ μ.support from fun _ h => h.1)).to_subtype

lemma start_sum : HasSum (fun i : Start μ d => mass μ i.val) (1-weight μ δ) := by
  have h₁ : HasSum ((range (R (μ:=μ) (d:=δ))).indicator (mass μ)) (weight μ δ) := by
    apply (J.weak.R_inj.hasSum_iff (fun _ hx => indicator_of_notMem hx _)).mp
    simpa only [Function.comp_def,indicator_of_mem (mem_range_self _),weight,
      show (w (μ:=μ) (d:=δ)) = q by exact funext J.geom,q] using
      (J.weak.endpoints J.cut).2.hasSum
  have he : (starts μ d).indicator (mass μ) = fun x =>
      mass μ x-(range (R (μ:=μ) (d:=δ))).indicator (mass μ) x := by
    ext x
    by_cases hx : x ∈ μ.support
    · have hr : x ∈ range (R (μ:=μ) (d:=δ)) ↔ x-d ∈ μ.support := by
        constructor
        · rintro ⟨e,rfl⟩
          have hu := J.labels.1 e
          unfold gap at hu
          rw [show R e-d = L e by linarith]
          exact left e
        intro hv
        have hd := J.pos
        have hcut := J.short
        exact ⟨⟨(x-d,x),hv,hx,by dsimp;linarith,by dsimp;linarith⟩,rfl⟩
      by_cases hz : x-d ∈ μ.support <;> simp [indicator,hr,starts,hx,hz]
    simp [indicator,mass_off hx]
  have hs : HasSum ((starts μ d).indicator (mass μ)) (1-weight μ δ) := he.symm ▸
    (J.sep.masses J.pos).sub h₁
  exact ((Subtype.val_injective.hasSum_iff (g:=fun i : Start μ d => i.val)
    (fun x hx => indicator_of_notMem (by simpa using hx) _)).mpr hs).congr_fun
    (fun i => (indicator_of_mem i.property _).symm)
end Runs


end MMSE
