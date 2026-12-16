import ZFinite

/-! # Analytic Gaussian integrals and their first nonzero coefficients -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Horizon

variable {a b c d h B C D H L T s t r x y : ℝ} {m n k j : ℕ} {f g u v : ℝ → ℝ}
  {S : Finset ℝ} {A : ℝ → ℝ → ℝ}

structure Mode (g : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ g univ
  even : ∀ t, g (-t) = g t
  bound : ∃ B : ℝ, ∀ t, |g t| ≤ B

def Wave (f : ℝ → ℝ) : Prop :=
  ∃ (c : ℝ) (g : ℝ → ℝ), Mode g ∧ ∀ s ≥ 1, f s = c + ∫ t, warm g s t

lemma Mode.integrable (h : Mode g) (hs : 0 < s) : Integrable (warm g s) := by
  obtain ⟨B,hb⟩ := h.bound
  exact (heat_int hs).mul_bdd (c:=B) ((continuousOn_univ.mp h.analytic.continuousOn).aestronglyMeasurable)
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hb t)

lemma Mode.zero : Mode (0 : ℝ → ℝ) := ⟨analyticOnNhd_const,fun _ => rfl,0,by simp⟩

lemma Mode.add (hf : Mode f) (hg : Mode g) : Mode (fun t => f t + g t) := by
  obtain ⟨B,hb⟩ := hf.bound
  obtain ⟨C,hc⟩ := hg.bound
  exact ⟨fun z hz => (hf.analytic z hz).add (hg.analytic z hz),fun t => by rw [hf.even,hg.even],
    B+C,fun t => (abs_add_le _ _).trans (add_le_add (hb _) (hc _))⟩

lemma Mode.scale (hf : Mode f) (a : ℝ) : Mode (fun t => a*f t) := by
  obtain ⟨B,hb⟩ := hf.bound
  refine ⟨fun z hz => analyticAt_const.mul (hf.analytic z hz),fun t => by rw [hf.even],|a| * B,?_⟩
  intro t
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

lemma Wave.const (a : ℝ) : Wave (fun _ => a) :=
  ⟨a,0,Mode.zero,by simp [warm]⟩

lemma Wave.add (hf : Wave f) (hg : Wave g) : Wave (fun s => f s + g s) := by
  obtain ⟨x,u,hu,he⟩ := hf
  obtain ⟨y,v,hv,hk⟩ := hg
  refine ⟨x+y,_,hu.add hv,fun s hs => ?_⟩
  have h1 : warm (fun t => u t + v t) s = fun t => warm u s t + warm v s t := by
    ext t; simp [warm,mul_add]
  dsimp only
  rw [he s hs,hk s hs,h1,integral_add (hu.integrable (by linarith : 0 < s))
    (hv.integrable (by linarith : 0 < s))]
  ring

lemma Wave.scale (hf : Wave f) (a : ℝ) : Wave (fun s => a*f s) := by
  obtain ⟨x,u,hu,he⟩ := hf
  refine ⟨a*x,_,hu.scale a,fun s hs => ?_⟩
  have h1 : warm (fun t => a*u t) s = fun t => a*warm u s t := by
    ext t; simp [warm,mul_left_comm]
  dsimp only
  rw [he s hs,h1,integral_const_mul,mul_add]

lemma Mode.odd_zero (hg : Mode g) (n : ℕ) :
    iteratedDeriv (2*n+1) g 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2*n+1) g 0
  have hp : (-1:ℝ)^(2*n+1) = -1 := by rw [pow_succ, pow_mul,neg_one_sq,one_pow,one_mul]
  simp only [hg.even,neg_zero,hp,neg_one_smul] at h
  exact neg_eq_self.mp h.symm

lemma Mode.first (hg : Mode g) (hne : g ≠ 0) :
    ∃ j : ℕ, ∃ c : ℝ, c ≠ 0 ∧ Tendsto
      (fun s : ℝ => (√s)^(2*j+1) * ∫ t, warm g s t) atTop (𝓝 c) := by
  classical
  have h : ∃ n, iteratedDeriv n g 0 ≠ 0 := by
    simpa only [sub_zero] using analytic_deriv_witness hg.analytic Mode.zero.analytic hne
  have hn := Nat.find_spec h
  obtain ⟨j,hj|hj⟩ := Nat.even_or_odd' (Nat.find h)
  · obtain ⟨B,hb⟩ := hg.bound
    have ht := (peano_factor (n:=Nat.find h) hg.analytic.contDiff hb
      (fun i hi => not_not.mp (Nat.find_min h hi))).gaussian
    rw [hj] at ht hn
    refine ⟨j,_,?_,ht⟩
    rw [kernel_even]
    exact mul_ne_zero (by positivity) (div_ne_zero hn (by positivity))
  rw [hj] at hn
  exact (hn (hg.odd_zero j)).elim

def Leading (f : ℝ → ℝ) (H : ℝ) : Prop :=
  ∃ j : ℕ, (j = 0 ∨ Odd j) ∧ ∃ c : ℝ, c ≠ 0 ∧
    Tendsto (fun s : ℝ => (√s)^j * Real.exp (s*H) * f s) atTop (𝓝 c)

lemma Mode.tends_zero (hg : Mode g) :
    Tendsto (fun s : ℝ => ∫ t, warm g s t) atTop (𝓝 0) := by
  obtain ⟨B,hb⟩ := hg.bound
  have ht := (peano_factor (n:=0) hg.analytic.contDiff hb (by simp)).gaussian
  have hv := ht.div_atTop Real.tendsto_sqrt_atTop
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp only [pow_one,zero_add,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs).ne']

lemma Wave.leading (hf : Wave f) (hne : ¬ ∀ s ≥ 1, f s = 0) : Leading f 0 := by
  obtain ⟨c,g,hg,he⟩ := hf
  by_cases h : c = 0
  · subst c
    have hn : g ≠ 0 := by
      rintro rfl
      exact hne (fun s hs => by simp [he s hs,warm])
    obtain ⟨j,c,hc,ht⟩ := hg.first hn
    refine ⟨2*j+1,.inr ⟨j,rfl⟩,c,hc,ht.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    simp [he s hs]
  have ht := hg.tends_zero.const_add c
  rw [add_zero] at ht
  refine ⟨0,.inl rfl,c,h,ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  simp [he s hs]

lemma Wave.congr (hf : Wave f) (he : ∀ s ≥ 1, f s = g s) : Wave g := by
  obtain ⟨x,u,hu,h⟩ := hf
  exact ⟨x,u,hu,fun s hs => (he s hs).symm.trans (h s hs)⟩
end Horizon

end MMSE
