import AZCoords

/-! # Strict sign changes near the contact -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design Certificate
open scoped ContDiff

variable {x : Nine} {z₀ : Params} {A : Chart first z₀} {B : Chart Design.second z₀}

lemma response_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {q : Params → Triple ℝ} (C : Chart q z₀) (ho : IsOpen V)
    {z : E → Params} (hz : ContDiffOn ℝ ∞ z V) (hm : MapsTo z V C.U)
    {r s : E → ℝ} (hr : ContDiffOn ℝ ∞ r V) (hs : ContDiffOn ℝ ∞ s V)
    (hp : ∀ v ∈ V, 0 < s v) : ContDiffOn ℝ ∞ (fun v => C.response (r v) (z v) (s v)) V :=
  Sampling.eval_joint ho (fun i v => C.massAt (z v) i) (fun i v => r v * C.sites i (z v))
    s (fun i => (C.weights i).comp hz hm) (fun i => hr.mul ((C.smooth i).comp hz hm))
    hs (fun _ hv => C.mass_pos (hm hv)) hp

variable {z : Coords}

lemma discrepancy_continuous (hz : reduce z ∈ domain A B) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun w : Coords × ℝ => discrepancy A B w.1 w.2) (z,s) := by
  let V := (reduce ⁻¹' domain A B) ×ˢ Ioi (0:ℝ)
  have ho : IsOpen V := ((domain_open A B).preimage reduce_smooth.continuous).prod isOpen_Ioi
  have hv : (z,s) ∈ V := ⟨hz,hs⟩
  have h := (reduce_smooth.comp (contDiff_fst (F:=ℝ))).contDiffOn (s:=V)
  refine (ContDiffOn.continuousOn (𝕜:=ℝ) (n:=∞) (ContDiffOn.sub ?_ ?_)).continuousAt (ho.mem_nhds hv)
  · exact response_on A ho h (fun _ hw => hw.1.1.1)
      (r:=fun w => w.1.1) (by fun_prop) contDiffOn_snd (fun _ hw => hw.2)
  exact response_on B ho h (fun _ hw => hw.1.1.2)
    (r:=fun _ => 1) contDiffOn_const contDiffOn_snd (fun _ hw => hw.2)

lemma Fit.signs (hz : Fit A B z) :
    (signedGap z < 0 → ∀ᶠ s in atTop, 0 < discrepancy A B z s) ∧
    (0 < signedGap z → ∀ᶠ s in atTop, discrepancy A B z s < 0) := by
  have h₁ : 0 < z.1 := hz.good.2
  have h := hz.left.scaled A hz.good.1.1 h₁
  have k := hz.right.scaled B hz.good.1.2 one_pos
  haveI := A.probability hz.good.1.1 z.1
  haveI := B.probability hz.good.1.2 1
  simp only [discrepancy,A.as_law hz.good.1.1,B.as_law hz.good.1.2,
    sub_pos,sub_neg,signedGap]
  simp only [one_mul] at k
  exact ⟨fun hs => h.larger_gap k (by rw [← mul_sub]; exact hs),
    fun hs => k.larger_gap h (by rw [← mul_sub]; exact hs)⟩

lemma Certificate.Contact.asymptotic (h : Contact x) {f : ℝ → ℝ}
    (hf : Expansion f (delta x)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f s < 0 := by
  unfold Expansion at hf
  have hc := hf.add_const (delta x 7)
  rw [zero_add] at hc
  filter_upwards [hc.eventually (gt_mem_nhds h.seventh_neg),self_mem_nhdsWithin] with s hs hs'
  have hp : 0 < s := hs'
  have hsum : ∑ n ∈ Finset.range 7, delta x n * s^n = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h.matched i (Finset.mem_range.mp hi),zero_mul]
  change (f s - polynomial (delta x) s)/s^7 + delta x 7 < 0 at hs
  rw [polynomial,Finset.sum_range_succ,hsum,zero_add] at hs
  field_simp at hs
  linarith only [hs]

lemma Certificate.Contact.crosses (h : Contact x) (C : Chart first (base (trunk x)))
    (D : Chart Design.second (base (trunk x))) :
    ∃ a b, 0 < a ∧ a < b ∧ discrepancy C D (origin x) a < 0 ∧
      0 < discrepancy C D (origin x) b := by
  obtain ⟨X,hX⟩ := C.model _ C.mem
  obtain ⟨Y,hY⟩ := D.model _ D.mem
  have he (s : ℝ) : discrepancy C D (origin x) s = mmse X.law s - mmse Y.law s := by
    simp only [discrepancy,reduce_origin,show (origin x).1 = 1 from rfl,C.scaled X hX one_pos,
      D.scaled Y hY one_pos,one_pow,one_mul]
  have hL : Sites (first (base (trunk x))) (x 5) (x 6) := by
    rw [base_first]
    exact h.spacings.1
  obtain ⟨h₁,h₁',h₁''⟩ := hL.actual X
  obtain ⟨h₂,h₂',h₂''⟩ := h.spacings.2.actual Y
  have hp := h₁.larger_product h₂ h.gap_eq (by
    rw [h₁',h₁'',h₂',h₂'',base_first]
    exact h.product)
  have hv := (expansion_law X).sub (expansion_law Y)
  rw [show (fun n => (first (base (trunk x))).term n - (Design.second (base (trunk x))).term n)
    = delta x by rw [base_first]; rfl] at hv
  obtain ⟨a,ha,ha'⟩ := ((h.asymptotic hv).and self_mem_nhdsWithin).exists
  obtain ⟨b,hb,hb'⟩ := (hp.and (eventually_gt_atTop a)).exists
  exact ⟨a,b,ha',hb',by rw [he]; exact ha,by rw [he]; exact sub_pos.mpr hb⟩


end Sharp

end Three

end MMSE
