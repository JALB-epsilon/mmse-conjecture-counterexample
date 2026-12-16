import MTriple

/-! # Leading terms after the exact cancellation of adjacent intervals -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r P Q W : ℝ}
  {m n i j k : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}

def adjacentPart (S : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) :=
  ∑ e ∈ links S, chord w e*transform (extent e) (tilt w e) s

lemma remove_adjacent (hw : ∀ x ∈ S, 0 < w x) (hs : 0 < s) :
    blockMM S w s - adjacentPart S w s =
      ∑ e ∈ spans S \ links S, contribution S w s e := by
  rw [telescope hw,Finset.sum_sdiff_eq_sub link_span,adjacentPart]
  congr 1
  exact Finset.sum_congr rfl fun e he => (link_value hw he hs).symm

lemma nonlink_mid (he : e ∈ spans S \ links S) : (middle S e).Nonempty := by
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp he
  exact Finset.nonempty_iff_ne_empty.mpr fun hz => h2 (link_iff.mpr ⟨h1,hz⟩)

lemma exp_tail_zero (h : T < a) (C : ℝ) :
    Tendsto (fun s => Real.exp (s*T)*(C*Real.exp (-s*a))) atTop (𝓝 0) := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr h))).const_mul C
  rw [mul_zero] at ht
  refine ht.congr fun s => ?_
  simp only [Function.comp_apply,id]
  rw [mul_left_comm,←Real.exp_add]
  congr 2
  ring

lemma negligible_mid (hw : ∀ x ∈ S, 0 < w x) (he : e ∈ spans S) (hx : x ∈ middle S e)
    (ht : T < (x-e.1)*(e.2-x)) :
    Tendsto (fun s => Real.exp (s*T)*contribution S w s e) atTop (𝓝 0) := by
  have H := span_inside hw he
  apply squeeze_zero' _ _ (exp_tail_zero ht ((e.2-e.1)^2*(w e.1*w e.2/w x)))
  · exact Eventually.of_forall fun s => (mul_pos (Real.exp_pos _) (H.strict s)).le
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  exact mul_le_mul_of_nonneg_left (H.faster hx hs) (Real.exp_pos _).le

lemma residual_limit (hw : ∀ x ∈ S, 0 < w x) (g : ℝ × ℝ → ℝ)
    (ht : ∀ e ∈ spans S \ links S,
      Tendsto (fun s => Real.exp (s*T)*contribution S w s e) atTop (𝓝 (g e))) :
    Tendsto (fun s => Real.exp (s*T)*(blockMM S w s - adjacentPart S w s)) atTop
      (𝓝 (∑ e ∈ spans S \ links S, g e)) := by
  refine (tendsto_finset_sum _ ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [remove_adjacent hw hs,Finset.mul_sum]

def LargerProducts (S : Finset ℝ) (T : ℝ) (F : ℝ × ℝ → Prop) : Prop :=
  ∀ l ∈ S, ∀ r ∈ S, F (l,r) → ∀ x ∈ S, l < x → x < r → T < (x-l)*(r-x)

lemma LargerProducts.small {F : ℝ × ℝ → Prop} (h : LargerProducts S T F)
    (hw : ∀ x ∈ S, 0 < w x) (he : e ∈ spans S \ links S) (hf : F e) :
    Tendsto (fun s => Real.exp (s*T)*contribution S w s e) atTop (𝓝 0) := by
  have h0 := (Finset.mem_sdiff.mp he).1
  obtain ⟨hl,hr,_⟩ := span_iff.mp h0
  obtain ⟨x,hx⟩ := nonlink_mid he
  obtain ⟨h1,h2,h3⟩ := mid_iff.mp hx
  exact negligible_mid hw h0 hx (h _ hl _ hr hf x h1 h2 h3)

theorem residual_small (hw : ∀ x ∈ S, 0 < w x)
    (h : LargerProducts S T (fun _ => True)) :
    Tendsto (fun s => Real.exp (s*T)*(blockMM S w s - adjacentPart S w s)) atTop (𝓝 0) := by
  simpa using residual_limit (T:=T) hw (fun _ => 0) (fun _ he => h.small hw he trivial)

theorem residual_triple (hw : ∀ x ∈ S, 0 < w x) (he : e ∈ spans S)
    (hm : middle S e = {x}) (hb : BalancedGaps (x-e.1) (e.2-x))
    (ht : (x-e.1)*(e.2-x) = T) (h : LargerProducts S T (fun f => f ≠ e)) :
    Tendsto (fun s => Real.exp (s*T)*(blockMM S w s - adjacentPart S w s)) atTop
      (𝓝 (w e.1*w e.2/w x*(2*(x-e.1)*(e.2-x)))) := by
  have he' : e ∈ spans S \ links S := Finset.mem_sdiff.mpr ⟨he,fun hh =>
    (Finset.singleton_ne_empty _) (hm.symm.trans (link_iff.mp hh).2)⟩
  let g := fun f => if f = e then w e.1*w e.2/w x*(2*(x-e.1)*(e.2-x)) else 0
  have hg : ∑ f ∈ spans S \ links S, g f = w e.1*w e.2/w x*(2*(x-e.1)*(e.2-x)) := by
    simp [g,he']
  rw [←hg]
  refine residual_limit hw g fun f hf => ?_
  by_cases hfe : f = e
  · subst f
    have H := span_inside hw he
    rw [hm] at H
    simp only [g,if_true,contribution,hm,←ht]
    exact triple_limit H hb
  · simp only [g,if_neg hfe]
    exact h.small hw hf hfe

end MMSE
