import UZSetup

/-! # Combining finite spectral approximations -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

namespace Spectral

open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}

/-- Approximation by finitely many translated scores, with separate budgets for
the number of terms, sum of absolute coefficients, and weighted uniform error. -/
def Fits (p : Pattern m d) (H L : ℝ) (f : ℝ → ℂ) (A B E : ℝ) : Prop :=
  ∃ (n : ℕ) (N t : Fin n → ℝ) (w : Fin n → ℂ),
    (n:ℝ) ≤ A ∧ (∀ i, H ≤ N i ∧ N i ≤ 500*L) ∧
    (∀ i, |t i| ≤ L/10) ∧ (∑ i, ‖w i‖) ≤ B ∧
    ∀ ω : ℝ, cost ω * ‖f ω -
      ∑ i, (w i * Complex.exp (-I*t i*ω)) * p.score (N i) ω‖ ≤ E

namespace Fits

lemma mono (h : Fits p H L f A B E)
    (hH : H' ≤ H) (hA : A ≤ A') (hB : B ≤ B') (hE : E ≤ E') :
    Fits p H' L f A' B' E' := by
  obtain ⟨n,N,t,w,hn,hN,ht,hw,he⟩ := h
  exact ⟨n,N,t,w,hn.trans hA,fun i => ⟨hH.trans (hN i).1,(hN i).2⟩,
    ht,hw.trans hB,fun x => (he x).trans hE⟩

lemma adjust (h : Fits p H L f A B E) (hd : ∀ ω, cost ω * ‖g ω - f ω‖ ≤ D) :
    Fits p H L g A B (D+E) := by
  obtain ⟨n,N,t,w,hn,hN,ht,hw,he⟩ := h
  refine ⟨n,N,t,w,hn,hN,ht,hw,fun x => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (f x) _)
    (cost_pos x).le).trans ?_
  rw [mul_add]
  exact add_le_add (hd x) (he x)

lemma of_fintype {ι : Type*} [Fintype ι] (N t : ι → ℝ) (w : ι → ℂ)
    (hn : (Fintype.card ι : ℝ) ≤ A) (hN : ∀ i, H ≤ N i ∧ N i ≤ 500*L)
    (ht : ∀ i, |t i| ≤ L/10) (hw : (∑ i, ‖w i‖) ≤ B)
    (he : ∀ ω : ℝ, cost ω * ‖f ω -
      ∑ i, (w i * Complex.exp (-I*t i*ω)) * p.score (N i) ω‖ ≤ E) :
    Fits p H L f A B E := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,N ∘ e,t ∘ e,w ∘ e,hn,fun i => hN _,fun i => ht _,?_,?_⟩
  · exact (e.sum_comp (fun i => ‖w i‖)).trans_le hw
  · intro x
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun i => (w i * Complex.exp (-I*t i*x)) * p.score (N i) x)]
    exact he x


private lemma sum_bound {b : ℝ} {v : Fin n → ℝ} (h : ∀ i, v i ≤ b) :
    (∑ i, v i) ≤ n*b := by
  simpa using Finset.sum_le_card_nsmul Finset.univ v b (fun i _ => h i)

lemma sum {F : Fin n → ℝ → ℂ} (h : ∀ i, Fits p H L (F i) A B E) :
    Fits p H L (fun x => ∑ i, F i x) (n*A) (n*B) (n*E) := by
  classical
  unfold Fits at h
  choose k N t w hs using h
  refine of_fintype (ι:=Σ i, Fin (k i)) (fun i => N i.1 i.2)
    (fun i => t i.1 i.2) (fun i => w i.1 i.2) ?_
    (fun i => (hs i.1).2.1 i.2) (fun i => (hs i.1).2.2.1 i.2) ?_ ?_
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,Nat.cast_sum]
    exact sum_bound fun i => (hs i).1
  · rw [Fintype.sum_sigma]
    exact sum_bound fun i => (hs i).2.2.2.1
  · intro x
    rw [Fintype.sum_sigma,← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (cost_pos x).le).trans ?_
    rw [Finset.mul_sum]
    exact sum_bound fun i => (hs i).2.2.2.2 x

lemma add (hf : Fits p H L f A B E) (hg : Fits p H L g A B E) :
    Fits p H L (fun x => f x + g x) (2*A) (2*B) (2*E) := by
  let F : Fin 2 → ℝ → ℂ := fun i => if i = 0 then f else g
  have h (i : Fin 2) : Fits p H L (F i) A B E := by
    unfold F
    split
    · exact hf
    · exact hg
  simpa [Fin.sum_univ_two,F] using sum h

end Fits

end Spectral

end Inverse

end MMSE
