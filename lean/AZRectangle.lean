import AZEdges
import AXStable

/-! # A common zero for eight measurements in a full neighborhood -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design

abbrev Experiment := ℝ × Six × ℝ × ℝ
abbrev State := Experiment × ℝ × ℝ
def request (w : State) : Request := (w.1.1 * √w.2.1,w.1.2.1,w.2.2)
def anchor (t : Six) (R : ℝ) : Experiment := (0,t,1,R)

lemma request_cont : Continuous request := by unfold request; fun_prop

lemma request_anchor (t : Six) (R r y : ℝ) : request (anchor t R,r,y) = (0,t,y) := by
  simp [request,anchor]

variable {z₀ : Params} {A : Chart first z₀} {B : Chart Design.second z₀} {f : Request → Coords}

def responseAt (A : Chart first z₀) (B : Chart Design.second z₀)
    (f : Request → Coords) (time : Experiment → ℝ) (w : State) : ℝ :=
  discrepancy A B (f (request w)) (w.2.1 * time w.1)

lemma Meets.continuous {w : State} (h : Meets A B f (request w)) {time : Experiment → ℝ}
    (hc : Continuous time) (hr : 0 < w.2.1) (ht : 0 < time w.1) :
    ContinuousAt (responseAt A B f time) w := by
  have hd := discrepancy_continuous h.fit.good (mul_pos hr ht)
  exact hd.comp (f:=fun v : State => (f (request v),v.2.1*time v.1))
    ((h.cont.comp request_cont.continuousAt).prodMk_nhds
      (show ContinuousAt (fun v : State => v.2.1*time v.1) w by fun_prop))

def NearZero (A : Chart first z₀) (B : Chart Design.second z₀)
    (f : Request → Coords) (p : Coords → Prop) (a : ℝ) (w : State) : Prop :=
  Meets A B f (request w) ∧ discrepancy A B (f (request w)) a < 0 ∧ p (f (request w))

def Matches (A : Chart first z₀) (B : Chart Design.second z₀)
    (p : Coords → Prop) (a b : ℝ) (v : Experiment) : Prop :=
  ∃ r ∈ Icc a b, ∃ z, Fit A B z ∧ p z ∧ discrepancy A B z a < 0 ∧
    (0 < v.1 → ∀ i, discrepancy A B z (r*(v.1^2*v.2.1 i)) = 0) ∧
    discrepancy A B z (r*v.2.2.1) = 0 ∧ discrepancy A B z (r*v.2.2.2) = 0

lemma matching_near {p : Coords → Prop} {a b e : ℝ} {t : Six} (ha : 0 < a) (hab : a < b) (he : 0 < e)
    (h : ∀ y ∈ Icc (-e) e, ∀ᶠ v in 𝓝 ((0:ℝ),t,y), regionSigns A B f a b v ∧ p (f v)) :
    ∃ R > (1:ℝ), ∀ᶠ v in 𝓝 (anchor t R), Matches A B p a b v := by
  obtain ⟨R,hR,hfar⟩ := sign_far (t:=t) (A:=A) (B:=B) (f:=f) (b:=b) ha he
    (fun y hy => (h y hy).mono (fun _ hv => hv.1))
  let T₁ : Experiment → ℝ := fun v => v.2.2.1
  let T₂ : Experiment → ℝ := fun v => v.2.2.2
  let F := responseAt A B f T₁
  let G := responseAt A B f T₂
  have hv (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (-e) e) :
      ∀ᶠ v in 𝓝 (anchor t R,z), NearZero A B f p a v ∧ ContinuousAt F v ∧ ContinuousAt G v := by
    have hm : ∀ᶠ v in 𝓝 (anchor t R,z), regionSigns A B f a b (request v) ∧ p (f (request v)) :=
      (request_cont.continuousAt (x:=(anchor t R,z))).eventually (by
        simp only [request,anchor,zero_mul]; exact h _ hz.2)
    have hpos : ∀ᶠ v in 𝓝 (anchor t R,z), 0 < v.2.1 ∧ 0 < T₁ v.1 ∧ 0 < T₂ v.1 := by
      have hc : Continuous T₁ := by unfold T₁; fun_prop
      have hd : Continuous T₂ := by unfold T₂; fun_prop
      refine Eventually.and ?_ (Eventually.and ?_ ?_)
      · exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (ha.trans_le hz.1.1)
      · exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (show (0:ℝ) < 1 by norm_num)
      exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (one_pos.trans hR)
    filter_upwards [hm,hpos] with v hm' hp
    exact ⟨⟨hm'.1.1,hm'.1.2.1,hm'.2⟩,hm'.1.1.continuous (by unfold T₁; fun_prop) hp.1 hp.2.1,
      hm'.1.1.continuous (by unfold T₂; fun_prop) hp.1 hp.2.2⟩
  have hl (y : ℝ) (hy : y ∈ Icc (-e) e) : F (anchor t R,a,y) < 0 := by
    simp only [F,responseAt,request,T₁,anchor,mul_one,zero_mul]
    exact (h y hy).self_of_nhds.1.2.1
  have hr (y : ℝ) (hy : y ∈ Icc (-e) e) : 0 < F (anchor t R,b,y) := by
    simp only [F,responseAt,request,T₁,anchor,mul_one,zero_mul]
    exact (h y hy).self_of_nhds.1.2.2
  have hb (r : ℝ) (hr : r ∈ Icc a b) : G (anchor t R,r,-e) < 0 := by
    rw [show G = responseAt A B f T₂ from rfl,responseAt,request_anchor]
    exact (hfar r hr).1
  have ht (r : ℝ) (hr : r ∈ Icc a b) : 0 < G (anchor t R,r,e) := by
    rw [show G = responseAt A B f T₂ from rfl,responseAt,request_anchor]
    exact (hfar r hr).2
  refine ⟨R,hR,?_⟩
  filter_upwards [rectangle_eventually hab.le (show -e ≤ e by linarith) hv hl hr hb ht] with v hm
  obtain ⟨⟨r,y⟩,hz,⟨h₁,h₂,hp'⟩,h₃,h₄⟩ := hm
  have hp : 0 < r := ha.trans_le hz.1.1
  refine ⟨r,hz.1,_,h₁.fit,hp',h₂,fun hpos i => ?_,h₃,h₄⟩
  have h₅ := h₁.low (mul_pos hpos (Real.sqrt_pos.mpr hp)) i
  change discrepancy A B _ ((v.1 * √r)^2 * v.2.1 i) = 0 at h₅
  rw [mul_pow,Real.sq_sqrt hp.le,mul_comm (v.1^2),mul_assoc] at h₅
  exact h₅


end Sharp

end Three

end MMSE
