import MIdentification

/-! # Exponentially accurate samples and a sharp separation scale -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x y z s d a b h t u : ℝ} {n m i j k : ℕ}
variable {T C δ r : ℝ}

def precise (μ ν : Measure ℝ) (b h T : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    |mmse μ (b+h*n)-mmse ν (b+h*n)| ≤ C*Real.exp (-(b+h*n)*T)

lemma rate_increasing (hd : 0 < d) (ha : d < a) : rate d < rate a := by
  unfold rate
  nlinarith

lemma cutoff (hd : 0 < d) (ht : rate d < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ d < 2*δ ∧ rate (2*δ) ≤ T := by
  let r := min (2*d) (√(8*T))
  have hl : d < r := lt_min (by linarith) ((Real.lt_sqrt hd.le).mpr (by unfold rate at ht;linarith))
  refine ⟨r/2,by linarith,by linarith [show r ≤ 2*d from min_le_left _ _],by linarith,?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),rate]
  have h0 : 0 ≤ 8*T := by unfold rate at ht;nlinarith
  have hv := pow_le_pow_left₀ (hd.trans hl).le (show r ≤ √(8*T) from min_le_right _ _) 2
  rw [Real.sq_sqrt h0] at hv
  linarith

omit [IsProbabilityMeasure μ] in
lemma Spaced.weaken (H : Spaced μ d) (h : δ ≤ d) : Spaced μ δ :=
  fun _ hx _ hy hxy => h.trans (H _ hx _ hy hxy)

omit [IsProbabilityMeasure μ] in
lemma narrow_of_common (hc : common μ d r) (h : δ ≤ d) : narrow μ d δ r := by
  have hf (e : Edge μ δ) : e.val ∈ closePair μ d :=
    ⟨Edge.left e,Edge.right e,Edge.ordered e,
      (Edge.short e).trans_le (by linarith)⟩
  exact ⟨fun e => hc.1 ⟨_,hf e⟩,fun e => hc.2 ⟨_,hf e⟩⟩

namespace precise
variable (he : precise μ ν b h T) (hh : 0 < h)
include he hh

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma tail (ht : s ≤ T) :
    ∃ u C : ℝ, 1 ≤ u ∧ 0 ≤ C ∧ ∀ n : ℕ,
      |mmse μ (u+h*n)-mmse ν (u+h*n)| ≤ C*Real.exp (-(u+h*n)*s) := by
  obtain ⟨C,hC,hb⟩ := he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.and ((snr_limit b hh).eventually (eventually_ge_atTop 1)))
  refine ⟨b+h*N,C,(hN N le_rfl).2,hC,fun n => ?_⟩
  rw [add_assoc,←mul_add,←Nat.cast_add]
  obtain ⟨h1,h2⟩ := hN (N+n) (Nat.le_add_right _ _)
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (by linarith))) hC)

lemma separation (hj : Integrable (fun x : ℝ => x^2) ν)
    (H : Spaced μ d) (hd : 0 < d) (ht : rate d ≤ T)
    (hi : Integrable (fun x : ℝ => x^2) μ) : Spaced ν d := by
  obtain ⟨u,C,hu,_,ha⟩ := he.tail hh ht
  apply spaced_of_bound (c:=tailMass d+C) hj
  rw [frequently_atTop]
  intro z
  obtain ⟨n,hn⟩ := ((snr_limit u hh).eventually (eventually_ge_atTop z)).exists
  refine ⟨_,hn,?_⟩
  have hl : 1 ≤ u+h*n := hu.trans (le_add_of_nonneg_right (by positivity))
  have hf := (abs_le.mp (ha n)).1
  unfold rate at hf
  change mmse ν (u+h*n) ≤ _
  linarith [H.upper hi hd hl]
end precise

lemma difference_approx (hi : Integrable (fun x : ℝ => x^2) μ)
    (hj : Integrable (fun x : ℝ => x^2) ν) (hd : 0 < d)
    (H : Spaced μ d) (J : Spaced ν d) (hs : 1 ≤ s)
    (he : |mmse μ s-mmse ν s| ≤ C*Real.exp (-s*rate (2*d))) :
    |(J.mix hd).value s-(H.mix hd).value s| ≤
      (C+|tailMass (2*d)|)*Real.exp (-s*rate (2*d)) := by
  have hu : 0 < s := by linarith
  rw [H.mix_value hd hi hu,J.mix_value hd hj hu]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add (le_refl C) (le_abs_self _))
    (Real.exp_pos _).le)
  rw [rate,abs_le]
  rw [rate,abs_le] at he
  constructor <;> linarith [H.residual_nonneg hd hi s,J.residual_nonneg hd hj s,
    H.residual hd hi hs,J.residual hd hj hs]


end MMSE
