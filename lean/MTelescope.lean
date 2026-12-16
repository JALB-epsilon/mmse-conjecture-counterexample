import MIntervals

/-! # The finite interval identity for the integrated loss -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}

def Consecutive (A B : Finset ℝ) : Prop :=
  A ⊆ B ∧ ∀ l ∈ A, ∀ r ∈ A, ∀ x ∈ B, l < x → x < r → x ∈ A

lemma Consecutive.same (h : Consecutive A B) (he : e ∈ spans A) :
    middle A e = middle B e :=
  middle_congr h.1 (h.2 _ (span_iff.mp he).1 _ (span_iff.mp he).2.1)

lemma Consecutive.sum (h : Consecutive A B) (w : ℝ → ℝ) (s : ℝ) :
    ∑ e ∈ spans A, contribution A w s e = ∑ e ∈ spans A, contribution B w s e :=
  Finset.sum_congr rfl fun _ he => by rw [contribution,contribution,h.same he]

namespace Ends
variable (H : Ends S l r)
include H
lemma dropl : Consecutive (S.erase l) S := by
  refine ⟨Finset.erase_subset _ _,fun a ha _ _ x hx h _ => Finset.mem_erase.mpr ⟨?_,hx⟩⟩
  exact ((H.min a (Finset.mem_erase.mp ha).2).trans_lt h).ne'
lemma dropr : Consecutive (S.erase r) S := by
  refine ⟨Finset.erase_subset _ _,fun _ _ b hb x hx _ h => Finset.mem_erase.mpr ⟨?_,hx⟩⟩
  exact (h.trans_le (H.max b (Finset.mem_erase.mp hb).2)).ne
omit H in
lemma core (S : Finset ℝ) (l r : ℝ) : Consecutive (middle S (l,r)) S := by
  refine ⟨Finset.filter_subset _ _,fun a ha b hb x hx h1 h2 => mid_iff.mpr ⟨hx,?_,?_⟩⟩
  · exact (mid_iff.mp ha).2.1.trans h1
  exact h2.trans (mid_iff.mp hb).2.2

lemma step (w : ℝ → ℝ) (s : ℝ) :
    contribution S w s (l,r) =
      blockMM S w s + blockMM (middle S (l,r)) w s -
        (blockMM (S.erase r) w s + blockMM (S.erase l) w s) := by
  unfold contribution increment
  dsimp only
  rw [H.cut_l,H.cut_r,Finset.insert_erase H.left]
end Ends

lemma singleton_value (hp : 0 < w x) (s : ℝ) : blockMM {x} w s = 0 := by
  have he (y : ℝ) : blockRisk {x} w s y = 0 :=
    energy_single (show 0 < scores w s y x from mul_pos hp (K_pos _ _ _))
  simp only [blockMM,he,integral_zero]

theorem telescope (hw : ∀ x ∈ S, 0 < w x) (s : ℝ) :
    blockMM S w s = ∑ e ∈ spans S, contribution S w s e := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,blockMM,blockRisk,spans]
    obtain ⟨l,hl,h1⟩ := S.exists_min_image id h
    obtain ⟨r,hr,h2⟩ := S.exists_max_image id h
    change ∀ x ∈ S, l ≤ x at h1
    change ∀ x ∈ S, x ≤ r at h2
    rcases (h1 _ hr).eq_or_lt with he|he
    · have hh : S = {l} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hl,fun x hx => by linarith [h1 _ hx,h2 _ hx]⟩
      have hp := hw l hl
      rw [hh,singleton_value hp]
      simp [spans,Finset.filter_singleton]
    have H : Ends S l r := ⟨hl,hr,he,h1,h2⟩
    have aux (A : Finset ℝ) (ha : A ⊂ S) (hc : Consecutive A S) :
        (∑ e ∈ spans A, contribution S w s e) = blockMM A w s :=
      (hc.sum w s).symm.trans (ih A ha (fun x hx => hw x (ha.1 hx))).symm
    have hf := Finset.sum_union_inter (s₁:=spans (S.erase l)) (s₂:=spans (S.erase r))
      (f:=contribution S w s)
    rw [H.front_back,H.both,aux _ H.mid_lt (Ends.core _ _ _),
      aux _ (Finset.erase_ssubset hl) H.dropl,aux _ (Finset.erase_ssubset hr) H.dropr] at hf
    rw [←Finset.sum_erase_add _ _ H.span,H.step]
    linarith


end MMSE
