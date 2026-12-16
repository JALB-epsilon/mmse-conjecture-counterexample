import MFiniteLaw

/-! # Sharp upper and lower bounds across a missing interval -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}

lemma spans_mono (h : A ⊆ B) : spans A ⊆ spans B := by
  intro e he
  obtain ⟨h1,h2,h3⟩ := span_iff.mp he
  exact span_iff.mpr ⟨h h1,h h2,h3⟩

namespace Before
variable (h : Before A B d) (hd : 0 < d)
include h hd
lemma split (hw : ∀ x ∈ A ∪ B, 0 < w x) (s : ℝ) :
    blockMM (A ∪ B) w s = blockMM A w s+blockMM B w s+
      sumAt (A ∪ B) w (cross A B) s := by
  have hA := h.left hd
  have hB := h.right hd
  have hf : spans A ∪ spans B ⊆ spans (A ∪ B) :=
    Finset.union_subset (spans_mono hA.1) (spans_mono hB.1)
  rw [←sumAt_split hw hf,sumAt,Finset.sum_union (h.no_overlap hd),←hA.sum,←hB.sum,
    ←telescope (S:=A) (fun x hx => hw x (hA.1 hx)),
    ←telescope (S:=B) (fun x hx => hw x (hB.1 hx))]
  rfl

lemma bounds (hw : ∀ x ∈ A ∪ B, 0 < w x) (hA : A.Nonempty) (hB : B.Nonempty)
    (ht : T ≤ rate d) (hs : 0 ≤ s) :
    0 < blockMM (A ∪ B) w s-(blockMM A w s+blockMM B w s) ∧
    blockMM (A ∪ B) w s-(blockMM A w s+blockMM B w s) ≤
      distanceBound w (cross A B)*Real.exp (-s*T) := by
  rw [h.split hd hw s,add_sub_cancel_left]
  have hf : cross A B ⊆ spans (A ∪ B) := Finset.sdiff_subset
  refine ⟨sumAt_pos hw hf (h.exists_cross hd hA hB) s,
    sumAt_upper hw hf (fun e he => ht.trans ?_) hs⟩
  obtain ⟨ha,hb⟩ := h.crossing hd he
  have hu : d ≤ extent e := h _ ha _ hb
  rcases hu.eq_or_lt with heq|hl
  · rw [heq]
  exact (rate_increasing hd hl).le
end Before

def copyAt (A : Finset ℝ) (b : ℝ) := A.image (motion b 1)

lemma copy_far (ha : A.Nonempty) (d : ℝ) : ∃ b, Before A (copyAt A b) d := by
  let l := A.min' ha
  let r := A.max' ha
  refine ⟨r-l+d,fun x hx y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  have h1 : x ≤ r := A.le_max' _ hx
  have h2 : l ≤ z := A.min'_le _ hz
  unfold motion
  linarith

def splitWeight (S : Finset ℝ) (w : ℝ → ℝ) (b x : ℝ) :=
  if x ∈ S then (1/2)*w x else (1/2)*w (x-b)

lemma split_original (hx : x ∈ S) (w : ℝ → ℝ) (b : ℝ) : splitWeight S w b x = (1/2)*w x :=
  if_pos hx

lemma split_copy (h : Before S (copyAt S b) d) (hd : 0 < d) (hx : x ∈ S) (w : ℝ → ℝ) :
    splitWeight S w b (motion b 1 x) = (1/2)*w x := by
  have hv : motion b 1 x ∉ S := fun hh =>
    Finset.disjoint_left.mp (h.disjoint hd) hh (Finset.mem_image_of_mem _ hx)
  rw [splitWeight,if_neg hv]
  simp [motion]


end MMSE
