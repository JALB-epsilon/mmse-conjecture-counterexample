import UEEstimate
import UDStrip

/-! # Uniform local moment cancellation in the sector of analyticity -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.Cloud

variable {P Q : Cloud} {s : ℂ} {A a d : ℝ} {n : ℕ}
  {ι : Type*} {I : Finset ι} {H J : ι → Cloud} {c : ι → ℝ}

private lemma single_group (P : Cloud) : P.Groups {()} (fun _ => P) := by
  intro u
  simp

/-- Cancellation of the first n moments under an explicit denominator bound. -/
theorem Guarded.cancellation_single (hP : P.Guarded (2*A) s) (hQ : Q.Guarded (2*A) s)
    (hA : 16 ≤ A) (hs : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re)
    (hp : P.Controlled A) (hq : Q.Controlled A)
    (hm : P.Matched Q a d n) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤ cancellationCost * A^4 * (√‖s‖*d)^n * P.variation Q := by
  simpa using hP.cancellation hQ hA hs hn hp hq (single_group P) (single_group Q)
    (c:=fun _ => a) (fun _ _ => hm) hd

/-- The groupwise version retains the variation of each signed increment. -/
theorem cancellation (hs : Sector A s) (hP : P.Controlled A) (hQ : Q.Controlled A)
    (h : P.Groups I H) (j : Q.Groups I J)
    (hm : ∀ i ∈ I, (H i).Matched (J i) (c i) d n) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤
      cancellationCost * A^4 * (√‖s‖*d)^n * ∑ i ∈ I, (H i).variation (J i) :=
  (hP.guarded hs).cancellation (hQ.guarded hs) hs.large hs.pos hs.norm_le hP hQ h j hm hd

theorem Matched.cancellation (hm : P.Matched Q a d n) (hs : Sector A s)
    (hP : P.Controlled A) (hQ : Q.Controlled A) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤ cancellationCost * A^4 * (√‖s‖*d)^n * P.variation Q :=
  (hP.guarded hs).cancellation_single (hQ.guarded hs) hs.large hs.pos hs.norm_le hP hQ hm hd

lemma Groups.variation_le (h : P.Groups I H) (j : Q.Groups I J) :
    (∑ i ∈ I, (H i).variation (J i)) ≤ P.total + Q.total := by
  rw [h.total,j.total,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Cloud.variation_le _ _

theorem cancellation_total (hs : Sector A s) (hP : P.Controlled A) (hQ : Q.Controlled A)
    (h : P.Groups I H) (j : Q.Groups I J)
    (hm : ∀ i ∈ I, (H i).Matched (J i) (c i) d n) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤ 4 * cancellationCost * A^4 * (√‖s‖*d)^n := by
  obtain ⟨u,hu⟩ := P.nonempty
  obtain ⟨i,hi,_⟩ := h.cover hu
  have hdn := (hm i hi).d_nonneg
  have hc := cancellationCost_pos
  refine (cancellation hs hP hQ h j hm hd).trans ?_
  have hv := (h.variation_le j).trans (add_le_add hP.total_le hQ.total_le)
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

/-- The low-signal part of the nonlinear interaction estimate. -/
theorem cancellation_interaction (hs : Sector A s)
    (hP : P.Controlled A) (hQ : Q.Controlled A)
    (h : P.Groups I H) (j : Q.Groups I J)
    (hH : ∀ i ∈ I, (H i).Controlled A) (hJ : ∀ i ∈ I, (J i).Controlled A)
    (hm : ∀ i ∈ I, (H i).Matched (J i) (c i) d n) (hd : √‖s‖*d ≤ 1) :
    ‖(P.B s - Q.B s) - ∑ i ∈ I, ((H i).B s - (J i).B s)‖ ≤
      8 * cancellationCost * A^4 * (√‖s‖*d)^n := by
  obtain ⟨u,hu⟩ := P.nonempty
  obtain ⟨i,hi,_⟩ := h.cover hu
  have hdn := (hm i hi).d_nonneg
  have hc := cancellationCost_pos
  have h₁ := cancellation_total hs hP hQ h j hm hd
  have h₂ : ‖∑ i ∈ I, ((H i).B s - (J i).B s)‖ ≤
      cancellationCost * A^4 * (√‖s‖*d)^n * ∑ i ∈ I, (H i).variation (J i) := by
    rw [Finset.mul_sum]
    exact norm_sum_le_of_le _ fun k hk => (hm k hk).cancellation hs (hH k hk) (hJ k hk) hd
  have hv := (h.variation_le j).trans (add_le_add hP.total_le hQ.total_le)
  refine (norm_sub_le ..).trans ((add_le_add h₁
    (h₂.trans (mul_le_mul_of_nonneg_left hv (by positivity)))).trans_eq ?_)
  ring

end MMSE.Inverse.Cloud
