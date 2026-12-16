import MJensen

/-! # The MMSE lower bound identifies a uniform progression -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d a b h t u : ℝ} {n m i j k : ℕ}

open Edge
structure UniformGrid (μ : Measure ℝ) (a d : ℝ) (m : ℕ) : Prop where
  pos : 0 < d
  length : 0 < m
  support : μ.support = ↑(grid a d m)
  weights : ∀ x ∈ μ.support, mass μ x = (m:ℝ)⁻¹

namespace UniformGrid
variable (U : UniformGrid μ a d m)
include U

omit [IsProbabilityMeasure μ] in
lemma runs : Runs μ d d := by
  have hg (e : Edge μ d) := (grid_dif U.pos
    (show L e ∈ grid a d m by simpa [U.support] using left e)
    (show R e ∈ grid a d m by simpa [U.support] using right e)
    (ordered e)).2 (short e)
  refine ⟨?_,U.pos,U.pos,le_rfl,by linarith [U.pos],hg,fun e => ?_⟩
  · intro x hx y hy h
    rw [U.support] at hx hy
    exact (grid_dif U.pos hx hy h).1
  have hn : (m:ℝ) ≠ 0 := by have := U.length;positivity
  simp [ratio,p,q,U.weights _ (left e),U.weights _ (right e),hn]

omit [IsProbabilityMeasure μ] in
lemma start : a ∈ starts μ d := by
  refine ⟨by rw [U.support];exact grid_first _ _ U.length,?_⟩
  rw [U.support]
  exact fun h => (sub_lt_self a U.pos).not_ge (grid_bounds U.pos h).1

omit [IsProbabilityMeasure μ] in
lemma unique (z : Start μ d) : z.val = a := by
  have hz := z.property.1
  rw [U.support] at hz
  obtain ⟨i,hi,he⟩ := grid_mem.mp hz
  cases i with
  | zero => simpa using he
  | succ i =>
    exfalso
    apply z.property.2
    rw [U.support]
    exact grid_mem.mpr ⟨i,by omega,by rw [he,Nat.cast_succ];ring⟩

lemma edge_sum : 1-weight μ d = (m:ℝ)⁻¹ := by
  let z : Start μ d := ⟨a,U.start⟩
  have h1 := U.runs.start_sum.tsum_eq
  rw [tsum_eq_single z (fun u h => False.elim (h (Subtype.ext (U.unique u))))] at h1
  exact h1.symm.trans (U.weights _ z.property.1)

lemma formula (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    mmse μ s = (m:ℝ)⁻¹*total s d m := by
  have hm := U.length
  have hp : ∀ x ∈ grid a d m, mass μ x = (m:ℝ)⁻¹ :=
    fun x hx => U.weights _ (by rw [U.support];exact hx)
  rw [mmse_block hi U.support (fun x hx => by rw [hp x hx];positivity),
    block_scale (units_pos _) (by positivity : 0 < (m:ℝ)⁻¹)
      (fun x hx => by rw [hp x hx,units,mul_one]),total_at]

lemma shift {c : ℝ} (V : UniformGrid ν c d m) :
    ν = μ.map (fun x => (c-a)+x) := by
  apply transport U.pos U.runs.sep V.runs.sep (by fun_prop) (fun _ _ h => add_left_cancel h)
  intro x hx
  rw [U.weights x hx]
  apply (V.weights _ _).symm
  rw [V.support]
  rw [U.support] at hx
  obtain ⟨i,hi,he⟩ := grid_mem.mp hx
  exact grid_mem.mpr ⟨i,hi,by linarith⟩

lemma identify (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (hh : 0 < h) (he : agree μ ν b h) :
    ∃ c : ℝ, ν = μ.map (fun x => c+x) := by
  obtain ⟨H,hc,hw,_⟩ := he.recover hh hi hj U.pos U.runs.sep U.runs.labels
  have J : Runs ν d d := ⟨H,U.pos,U.pos,le_rfl,by linarith [U.pos],hc⟩
  obtain ⟨s,_,hs⟩ := he.once hh
  obtain ⟨a',ha,hp⟩ := J.uniform_law hj U.length (hw.symm ▸ U.edge_sum)
    (hs.symm.trans (U.formula hi s)).le
  exact ⟨a'-a,U.shift (c:=a') ⟨U.pos,U.length,ha,hp⟩⟩
end UniformGrid


end MMSE
