import AZRectangle

/-! # Opening the design coordinates around an ordered tuple -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

abbrev Eight := Fin 8 → ℝ

def standard : Six := fun i => (i.val:ℝ) + 1

lemma standard_allowed : standard ∈ allowed := by
  refine ⟨fun i => by unfold standard; positivity,fun i j hij => ?_⟩
  simpa [standard,Fin.ext_iff] using hij

def smallIndex (i : Fin 6) : Fin 8 := ⟨i.val,by omega⟩

def observe (a : ℝ) (t : Eight) : Experiment :=
  (a,fun i => t (smallIndex i) / a^2,t 6,t 7)

lemma observe_continuous (a : ℝ) : Continuous (observe a) := by unfold observe; fun_prop

def layout (a R : ℝ) : Eight := fun i =>
  if i.val < 6 then a^2 * (i.val+1:ℝ) else if i.val = 6 then 1 else R

lemma observe_layout {a : ℝ} (ha : 0 < a) (R : ℝ) :
    observe a (layout a R) = (a,standard,1,R) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  have hn := ha.ne'
  fin_cases i <;> norm_num [observe,smallIndex,layout,standard,hn]

lemma increasing {a R : ℝ} (ha : 0 < a) (hb : a^2*6 < 1) (hR : 1 < R) :
    StrictMono (layout a R) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  have h₀ := sq_pos_of_pos ha
  fin_cases i <;> norm_num [layout] <;> linarith

lemma ordered_near {t : Eight} (hp : 0 < t 0) (hm : StrictMono t) :
    ∀ᶠ v in 𝓝 t, (∀ i, 0 < v i) ∧ StrictMono v := by
  have h₁ : ∀ᶠ v in 𝓝 t, 0 < v 0 :=
    (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hp)
  have h₂ : ∀ᶠ v in 𝓝 t, ∀ i : Fin 7, v i.castSucc < v i.succ := by
    refine eventually_all.mpr fun i => ?_
    exact (isOpen_lt (continuous_apply i.castSucc) (continuous_apply i.succ)).mem_nhds
      (Fin.strictMono_iff_lt_succ.mp hm i)
  filter_upwards [h₁,h₂] with v hv h
  have hi := Fin.strictMono_iff_lt_succ.mpr h
  exact ⟨fun i => hv.trans_le (hi.monotone (Fin.zero_le i)),hi⟩

lemma observe_near {P : Experiment → Prop} {R : ℝ} (hR : 1 < R)
    (h : ∀ᶠ v in 𝓝 (anchor standard R), P v) :
    ∃ a > (0:ℝ), ∃ t : Eight,
      ∀ᶠ T in 𝓝 t, (∀ i, 0 < T i) ∧ StrictMono T ∧ P (observe a T) := by
  have ht : Tendsto (fun a : ℝ => (a,standard,(1:ℝ),R)) (𝓝[>] 0) (𝓝 (anchor standard R)) :=
    Design.down.prodMk_nhds tendsto_const_nhds
  have hv : ∀ᶠ a : ℝ in 𝓝[>] 0, a^2*6 < 1 :=
    ((Design.down.pow 2).mul_const 6).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a,ha,hb,hc⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (hv.and (ht.eventually h.eventually_nhds))).exists
  have hp : 0 < layout a R 0 := by simpa [layout] using pow_pos ha 2
  have hd : ∀ᶠ T in 𝓝 (layout a R), P (observe a T) :=
    (observe_continuous a).continuousAt.eventually (by rw [observe_layout ha]; exact hc)
  exact ⟨a,ha,layout a R,((ordered_near hp (increasing ha hb hR)).and hd).mono
    fun _ hv => ⟨hv.1.1,hv.1.2,hv.2⟩⟩

def dilation (c : ℝ) (t : Eight) : Eight := fun i => c^2*t i

lemma rescale_near {P : Eight → Prop} {t : Eight} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in 𝓝 t, (∀ i, 0 < T i) ∧ StrictMono T ∧ P T) :
    ∃ t : Eight, ∀ᶠ T in 𝓝 t, (∀ i, 0 < T i) ∧ StrictMono T ∧ P (dilation c T) := by
  let v : Eight := fun i => t i / c^2
  have he : dilation c v = t := by ext i; exact mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')
  have hd : Tendsto (dilation c) (𝓝 v) (𝓝 t) := by
    rw [← he]
    exact (show Continuous (dilation c) by unfold dilation; fun_prop).continuousAt
  refine ⟨v,?_⟩
  filter_upwards [hd.eventually h] with T hT
  exact ⟨fun i => pos_of_mul_pos_right (hT.1 i) (sq_nonneg c),
    fun i j hij => lt_of_mul_lt_mul_left (hT.2.1 hij) (sq_nonneg c),hT.2.2⟩


end Sharp

end Three

end MMSE
