import HXLeading
import HKWave
import HBSetup

/-! # Gaussian integrals on intervals and half-lines -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Horizon

variable {a b c d h B C D H L T s t r x y : ℝ} {m n k j : ℕ} {f g u v : ℝ → ℝ}
  {S : Finset ℝ} {A : ℝ → ℝ → ℝ}

def quad (H a y : ℝ) := H + a*y + y^2/2
def Q (H a s y : ℝ) := Real.exp (-s*quad H a y)

lemma Q.cont (H a s : ℝ) : Continuous (Q H a s) := by unfold Q quad; fun_prop

lemma Q.integrable (H a : ℝ) (hs : 0 < s) : Integrable (Q H a s) := by
  have h : Q H a s = fun x => Real.exp (-s*(H-a^2/2)) * heat s (x+a) := by
    ext x
    rw [Q,quad,heat,←Real.exp_add]
    congr 1
    ring
  rw [h]
  exact ((heat_int hs).comp_add_right a).const_mul _

lemma split_Ioi (h : a ≤ b) (hi : IntegrableOn f (Ioi a)) :
    (∫ y in Ioi a, f y) = (∫ y in Ioc a b, f y) + ∫ y in Ioi b, f y := by
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi h)),Ioc_union_Ioi_eq_Ioi h]

lemma shift_Ioi (f : ℝ → ℝ) (x : ℝ) : (∫ y in Ioi x, f y) =
    ∫ y in Ioi (0:ℝ), f (x+y) := by
  rw [←integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ x,
    ←integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (ae_of_all _ (fun y => by
    simp only [Set.indicator,mem_Ioi,lt_add_iff_pos_right]))

def ray (H a x s : ℝ) := √s * ∫ y in Ioi x, Q H a s y

lemma ray_approx (hH : 0 ≤ quad H a x) (ha : 0 ≤ a+x) (T : ℝ) :
    Approx T (√(2*π)/2) (ray H a x) := by
  apply ((Kernel.linear_wave ha).term hH
    (fun s hs => Kernel.linear_bound ha (zero_lt_one.trans_le hs)) T).congr
  intro s _
  dsimp only
  have he (y : ℝ) : Q H a s (x+y) = Real.exp (-s * quad H a x) *
      Real.exp (-s*((a+x)*y+y^2/2)) := by
    rw [Q,←Real.exp_add]
    unfold quad
    congr 1
    ring
  rw [ray,shift_Ioi (Q H a s) x]
  simp only [he,integral_const_mul,mul_left_comm]

lemma forward_quad (hab : a ≤ b) (ha : 0 ≤ d+a)
    (hA : 0 ≤ quad H d a) (hB : 0 ≤ quad H d b) (T : ℝ) :
    Approx T (√(2*π)) (fun s => √s * ∫ y in a..b, Q H d s y) := by
  have hh := (ray_approx hA ha T).sub (ray_approx hB (by linarith) T)
  rw [add_halves] at hh
  refine hh.congr (fun s hs => ?_)
  dsimp only [ray]
  rw [intervalIntegral.integral_of_le hab,split_Ioi hab
    (Q.integrable H d (zero_lt_one.trans_le hs)).integrableOn]
  ring

lemma backward_quad (hab : a ≤ b) (hb : d+b ≤ 0)
    (hA : 0 ≤ quad H d a) (hB : 0 ≤ quad H d b) (T : ℝ) :
    Approx T (√(2*π)) (fun s => √s * ∫ y in a..b, Q H d s y) := by
  have he (x : ℝ) : quad H (-d) (-x) = quad H d x := by simp [quad]
  have ha := forward_quad (d := -d) (neg_le_neg hab) (by linarith)
    (by rw [he];exact hB) (by rw [he];exact hA) T
  refine ha.congr (fun s _ => ?_)
  dsimp only
  rw [← intervalIntegral.integral_comp_neg (a:=a) (b:=b)]
  simp only [Q,he]

lemma quad_approx (hL : 0 ≤ L) (h : ∀ y ∈ Icc 0 L, 0 ≤ quad H a y) (T : ℝ) :
    Approx T (2*√(2*π)) (fun s => √s * ∫ y in Ioc 0 L, Q H a s y) := by
  have h0 := h 0 (left_mem_Icc.mpr hL)
  have h1 := h L (right_mem_Icc.mpr hL)
  simp_rw [← intervalIntegral.integral_of_le hL]
  have hh : √(2*π) ≤ 2*√(2*π) := by linarith [Real.sqrt_nonneg (2*π)]
  rcases le_or_gt 0 a with ha|ha
  · exact (forward_quad hL (by linarith) h0 h1 T).mono le_rfl hh
  rcases le_or_gt (a+L) 0 with h'|h'
  · exact (backward_quad hL h' h0 h1 T).mono le_rfl hh
  have hc : -a ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have h2 := h _ hc
  rw [two_mul]
  refine ((backward_quad hc.1 (by linarith) h0 h2 T).add
    (forward_quad hc.2 (by linarith) h2 h1 T)).congr (fun s _ => ?_)
  dsimp only
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    ((Q.cont _ _ _).intervalIntegrable 0 (-a)) ((Q.cont _ _ _).intervalIntegrable (-a) L)]

lemma Approx.bound (hf : Approx 0 B f) (hs : 1 ≤ s) : |f s| ≤ 2*B := by
  obtain ⟨S,A,hw,hb,he⟩ := hf
  have hh : |∑ H ∈ S, term A s H| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun H hH => ?_).trans (hb s hs))
    simpa only [mul_zero,Real.exp_zero,mul_one] using term_bound (A:=A) hs (hw H hH).1
  have he' := he s hs
  rw [mul_zero,Real.exp_zero,mul_one] at he'
  have ha := (abs_add_le _ _).trans (add_le_add he' hh)
  rwa [sub_add_cancel,←two_mul] at ha

lemma ray_zero (hH : 0 ≤ H) (ha : 0 ≤ a) (T : ℝ) :
    Approx T (√(2*π)/2) (fun s => √s * ∫ y in Ioi 0, Q H a s y) :=
  ray_approx (by simpa [quad] using hH) (by simpa using ha) T
end Horizon

end MMSE
