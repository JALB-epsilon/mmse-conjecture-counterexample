import ZData

/-! # Uniform exponential remainders on compact contours -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {S : Set ℂ} {a b c d t L : ℝ} {i k n : ℕ}
  {f g h : ℝ → ℂ → ℂ} {u v w : ℂ → ℂ} {z : ℂ}
  {X Y U V : Track} {P Q J K : TraceRow} {A B : Model}


lemma fac_mul (a b t : ℝ) : fac a t * fac b t = fac (a+b) t := by
  rw [fac,fac,fac,add_mul,Real.exp_add,Complex.ofReal_mul]

@[simp] lemma fac_zero (t : ℝ) : fac 0 t = 1 := by simp [fac]

lemma fac_ne (a t : ℝ) : fac a t ≠ 0 := by simp [fac]

lemma norm_fac (a t : ℝ) : ‖fac a t‖ = Real.exp (a*t) := by
  rw [fac,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

lemma expo_shrink (hb : 0 < b) (C : ℝ) :
    Tendsto (fun t => C*Real.exp (-b*t)) atTop (𝓝 0) := by
  have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)).const_mul C
  simpa [Function.comp_def] using hh

namespace Rapid

theorem estimate (hf : Rapid S f u) :
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ z ∈ S,
      ‖f t z-u z‖ ≤ C * Real.exp (-a*t) := by
  obtain ⟨_,a,ha,C,hC⟩ := hf
  refine ⟨a,ha,|C|+1,by positivity,?_⟩
  filter_upwards [hC] with t ht z hz
  exact (ht z hz).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.exp_pos _).le)

lemma together (hf : Rapid S f u) (hg : Rapid S g v) :
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, ∀ᶠ t in atTop, ∀ z ∈ S,
      ‖f t z-u z‖ ≤ C*Real.exp (-a*t) ∧ ‖g t z-v z‖ ≤ C*Real.exp (-a*t) := by
  obtain ⟨a,ha,c,hc,h1⟩ := hf.estimate
  obtain ⟨b,hb,d,hd,h2⟩ := hg.estimate
  refine ⟨min a b,lt_min ha hb,max c d,?_⟩
  filter_upwards [h1,h2,eventually_ge_atTop (0:ℝ)] with t ht ht' h0 z hz
  constructor
  · apply (ht z hz).trans
    gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
  · apply (ht' z hz).trans
    gcongr
    · exact le_max_right _ _
    · exact min_le_right _ _

lemma const (S : Set ℂ) (a : ℂ) : Rapid S (fun _ _ => a) (fun _ => a) := by
  refine ⟨continuousOn_const,1,zero_lt_one,0,?_⟩
  simp

lemma congr (hf : Rapid S f u) (he : ∀ᶠ t in atTop, ∀ z ∈ S, f t z = g t z)
    (he' : ∀ z ∈ S, u z = v z) : Rapid S g v := by
  obtain ⟨hc,a,ha,b,hb⟩ := hf
  refine ⟨hc.congr (fun z hz => (he' z hz).symm),a,ha,b,?_⟩
  filter_upwards [hb,he] with t ht hh z hz
  rw [←hh z hz,←he' z hz]
  exact ht z hz

lemma relabel (hf : Rapid S f u) (he : ∀ z ∈ S, u z = v z) : Rapid S f v :=
  hf.congr (Eventually.of_forall fun _ _ _ => rfl) he

lemma change_path (hf : Rapid S f u) (he : ∀ t z, f t z = g t z) : Rapid S g u :=
  hf.congr (Eventually.of_forall fun t z _ => he t z) (fun _ _ => rfl)

lemma neg (hf : Rapid S f u) : Rapid S (fun t z => -f t z) (fun z => -u z) := by
  obtain ⟨hc,a,ha,b,hb⟩ := hf
  refine ⟨hc.neg,a,ha,b,?_⟩
  filter_upwards [hb] with t ht z hz
  rw [show -f t z - -u z = -(f t z-u z) by ring,norm_neg]
  exact ht z hz

lemma add (hf : Rapid S f u) (hg : Rapid S g v) :
    Rapid S (fun t z => f t z+g t z) (fun z => u z+v z) := by
  obtain ⟨a,ha,b,hb⟩ := hf.together hg
  refine ⟨hf.1.add hg.1,a,ha,b+b,?_⟩
  filter_upwards [hb] with t ht z hz
  obtain ⟨h1,h2⟩ := ht z hz
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma sub (hf : Rapid S f u) (hg : Rapid S g v) :
    Rapid S (fun t z => f t z-g t z) (fun z => u z-v z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma small (hf : Rapid S f u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z ∈ S, ‖f t z-u z‖ < ε := by
  obtain ⟨_,a,ha,b,hb⟩ := hf
  filter_upwards [hb,(expo_shrink ha b).eventually (gt_mem_nhds hε)] with t ht hh z hz
  exact (ht z hz).trans_lt hh

lemma bounds (hf : Rapid S f u) (hs : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ z ∈ S, ‖f t z‖ ≤ C ∧ ‖u z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf.1
  refine ⟨1+|C|,by positivity,?_⟩
  filter_upwards [hf.small zero_lt_one] with t ht z hz
  constructor <;> linarith [norm_sub_norm_le (f t z) (u z),ht z hz,hC z hz,le_abs_self C]

lemma mul (hf : Rapid S f u) (hg : Rapid S g v) (hs : IsCompact S) :
    Rapid S (fun t z => f t z*g t z) (fun z => u z*v z) := by
  obtain ⟨a,ha,b,hb⟩ := hf.together hg
  obtain ⟨c,hc,h1⟩ := hf.bounds hs
  obtain ⟨d,hd,h2⟩ := hg.bounds hs
  refine ⟨hf.1.mul hg.1,a,ha,c*b+b*d,?_⟩
  filter_upwards [hb,h1,h2] with t ht ht₁ ht₂ z hz
  obtain ⟨h3,h4⟩ := ht z hz
  rw [show f t z * g t z - u z * v z =
    f t z * (g t z-v z) + (f t z-u z)*v z by ring,add_mul,mul_assoc,mul_right_comm b]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (ht₁ z hz).1 h4 (norm_nonneg _) hc.le)
    (mul_le_mul h3 (ht₂ z hz).2 (norm_nonneg _) ((norm_nonneg _).trans h3))

lemma lower_bound (hf : Rapid S f u) (hs : IsCompact S) (hn : ∀ z ∈ S, u z ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in atTop, ∀ z ∈ S, L ≤ ‖f t z‖ ∧ L ≤ ‖u z‖ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (hf.1.inv₀ hn)
  let d := (|C|+1)⁻¹
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hf.small (half_pos hd)] with t ht z hz
  have hp := hC z hz
  rw [norm_inv] at hp
  have hi : d ≤ ‖u z‖ := by
    unfold d
    exact (inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (hn z hz))).mpr
      (by linarith [le_abs_self C])
  have hq := ht z hz
  rw [norm_sub_rev] at hq
  constructor <;> linarith [norm_sub_norm_le (u z) (f t z)]

lemma nonzero (hf : Rapid S f u) (hs : IsCompact S) (hn : ∀ z ∈ S, u z ≠ 0) :
    ∀ᶠ t in atTop, ∀ z ∈ S, f t z ≠ 0 := by
  obtain ⟨L,hL,hl⟩ := hf.lower_bound hs hn
  filter_upwards [hl] with t ht z hz
  exact norm_pos_iff.mp (hL.trans_le (ht z hz).1)

lemma inv (hf : Rapid S f u) (hs : IsCompact S) (hn : ∀ z ∈ S, u z ≠ 0) :
    Rapid S (fun t z => (f t z)⁻¹) (fun z => (u z)⁻¹) := by
  obtain ⟨a,ha,b,hb,h1⟩ := hf.estimate
  obtain ⟨L,hL,h2⟩ := hf.lower_bound hs hn
  refine ⟨hf.1.inv₀ hn,a,ha,b/(L*L),?_⟩
  filter_upwards [h1,h2,hf.nonzero hs hn] with t ht hh hf0 z hz
  have hx := hn z hz
  have hy := hf0 z hz
  obtain ⟨hf',hu'⟩ := hh z hz
  rw [show (f t z)⁻¹ - (u z)⁻¹ = (u z - f t z)/(f t z*u z) by field_simp,
    norm_div,norm_mul,norm_sub_rev,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (ht z hz) (by positivity) (by gcongr)

lemma div (hf : Rapid S f u) (hg : Rapid S g v) (hs : IsCompact S) (hn : ∀ z ∈ S, v z ≠ 0) :
    Rapid S (fun t z => f t z/g t z) (fun z => u z/v z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hs hn) hs

lemma sq (hf : Rapid S f u) (hs : IsCompact S) :
    Rapid S (fun t z => (f t z)^2) (fun z => (u z)^2) := by
  simpa only [pow_two] using hf.mul hf hs

lemma shrink (hf : Rapid S f u) (hs : IsCompact S) (h : a < b) :
    Rapid S (fun t z => fac (a-b) t*f t z) (fun _ => 0) := by
  obtain ⟨C,_,hC⟩ := hf.bounds hs
  refine ⟨continuousOn_const,b-a,by linarith,C,?_⟩
  filter_upwards [hC] with t ht z hz
  rw [sub_zero,norm_mul,norm_fac,neg_sub,mul_comm C]
  exact mul_le_mul_of_nonneg_left (ht z hz).1 (Real.exp_pos _).le

end Rapid

end Low

end MMSE
