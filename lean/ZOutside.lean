import ZOrient
import ZGPole

/-! # Determination of the two extreme sites and asymmetric endpoints -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {S : Set ℂ} {a b c d t L : ℝ} {i k n : ℕ}
  {f g h : ℝ → ℂ → ℂ} {u v w : ℂ → ℂ} {z : ℂ}
  {X Y U V : Track} {P Q J K : TraceRow} {A B : Model}


lemma Rapid.restrict {T : Set ℂ} (h : Rapid T f u) (hs : S ⊆ T) : Rapid S f u := by
  obtain ⟨hc,b,hb,C,hf⟩ := h
  exact ⟨hc.mono hs,b,hb,C,hf.mono (fun _ ht z hz => ht z (hs hz))⟩

lemma Tracks.restrict {T : Set ℂ} (h : Tracks T a X P) (hs : S ⊆ T) : Tracks S a X P :=
  fun k => (h k).restrict hs

namespace Model

def turn (V : TraceRow) : TraceRow := fun z k => (-1:ℂ)^k*V (-z) k

lemma entire_turn (h : EntireRow P) : EntireRow (turn P) :=
  fun k => (differentiable_const _).mul ((h k).comp differentiable_neg)

lemma data_mirror (A : Model) (t : ℝ) (z : ℂ) (k : ℕ) :
    A.mirror.data t z k = (-1:ℂ)^k*A.data t (-z) k := by
  rw [data,data,mirror_R,mirror_moment,mul_left_comm]

lemma reverse_tracks {T : Set ℂ} (h : Tracks T a (A.data-B.data) P)
    (hs : ∀ z ∈ S, -z ∈ T) :
    Tracks S a (A.mirror.data-B.mirror.data) (turn P) := by
  intro k
  obtain ⟨hc,b,hb,C,hf⟩ := h k
  refine ⟨continuousOn_const.mul (hc.comp continuous_neg.continuousOn hs),b,hb,C,?_⟩
  filter_upwards [hf] with t ht z hz
  specialize ht _ (hs z hz)
  simp only [turn,Pi.sub_apply,data_mirror,←mul_sub] at *
  rw [mul_left_comm (fac a t),←mul_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact ht

lemma compare_radii (hs : IsCompact S) (ha : A.Valid S) (hb : B.Valid S)
    (hh : Detects S A.root (error A B)) : A.R ≤ B.R := by
  by_contra! h
  have hd : -(A.R^2/2) < -(B.R^2/2) := by nlinarith [A.pos,B.pos]
  have h0 := (risk_limit hs hb).shrink hs hd
  apply hh.reject (a:= -(A.R^2/2)) _ (outer_pole ha)
  refine ((risk_limit hs ha).sub h0).congr (Eventually.of_forall ?_) (fun z _ => sub_zero _)
  intro t z _
  rw [risk_scale,risk_scale,error,mul_sub,←mul_assoc,fac_mul,sub_add_cancel]

lemma compare_ends (hs : IsCompact S) (ha : A.Valid S) (hb : B.Valid S)
    (hh : Detects S A.root (error A B)) (hr : A.R = B.R) :
    A.SameEnds B ∨ A.SameEnds B.mirror := by
  by_contra! he
  apply hh.reject (a:= -(A.R^2/2)) _ (endpoint_pole ha hb hr he.1 he.2)
  exact ((risk_limit hs ha).sub (risk_limit hs hb)).change_path (paired hr)

lemma outer_rules (hs : IsCompact S) (ha : A.Valid S) (he : A.SameEnds B)
    (hh : Detects S A.root (error A B)) (hp : A.p (-A.R) ≠ A.p A.R) :
    ∀ x, A.p x = B.p x := by
  by_contra hn
  let T := S ∪ (fun z : ℂ => -z) '' S
  have ht : IsCompact T := hs.union (hs.image continuous_neg)
  obtain ⟨a,U,_,hu,h0,h1⟩ := diff_shell ht he hn
  have h2 := reverse_tracks (S:=S) h1 (fun z hz => Or.inr ⟨z,hz,rfl⟩)
  have hx : Tracks S 0 B.data A.edge := he.edge_eq ▸ B.data_limit hs
  have hy : Tracks S 0 B.mirror.data A.mirror.edge := he.mirrored.edge_eq ▸ B.mirror.data_limit hs
  have h3 := (A.data_limit hs).value_diff hx hs ha.1 (h1.restrict subset_union_left)
  have h4 := (A.mirror.data_limit hs).value_diff hy hs ha.2 h2
  apply hh.reject (a:=a+ -(A.R^2/2)) _ (unbalanced_pole ha hp hu (entire_turn hu) h0)
  apply (h3.add h4).change_path
  intro t z
  rw [←fac_mul,mul_assoc,←paired he.1,normRisk,normRisk]
  ring

end Model

end Low

end MMSE
