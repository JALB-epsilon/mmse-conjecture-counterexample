import ZSetup

/-! # Centering finite laws and recovering the original coordinates -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {A B : Model}

/-- A centered copy of a probability law, with the same integrated estimation risk. -/
def Realizes (μ : Measure ℝ) (A : Model) : Prop :=
  (∃ a : ℝ, ∀ x, A.p (x-a) = mass μ x) ∧
    ∀ s, blockMM A.S A.p s = mmse μ s

lemma exists_centered_model (hμ : μ.support.Finite)
    (h : ∃ x ∈ μ.support, ∃ z ∈ μ.support, x < z) : ∃ A : Model, Realizes μ A := by
  let S := hμ.toFinset
  have hS : μ.support = ↑S := hμ.coe_toFinset.symm
  have hn := support_ne hS
  obtain ⟨u,hu,hmin⟩ := S.exists_min_image id hn
  obtain ⟨v,hv,hmax⟩ := S.exists_max_image id hn
  simp only [id_eq] at hmin hmax
  obtain ⟨x,hx,z,hz,hxz⟩ := h
  rw [hS] at hx hz
  have huv := lt_of_le_of_lt (hmin x hx) (hxz.trans_le (hmax z hz))
  let a := (u+v)/2
  let R := (v-u)/2
  let p := fun t => mass μ (t+a)
  let T := S.image (motion (-a) 1)
  have hp (x : ℝ) : p (motion (-a) 1 x) = mass μ x := by
    simp only [p,motion,one_mul,show -a+x+a=x by ring]
  have hT (x : ℝ) (hx : x ∈ S) : motion (-a) 1 x ∈ T :=
    Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hL : -R ∈ T := by
    rw [show -R = motion (-a) 1 u by unfold a R motion; ring]
    exact hT u hu
  have hR : R ∈ T := by
    rw [show R = motion (-a) 1 v by unfold a R motion; ring]
    exact hT v hv
  have hb (t) (ht : t ∈ T) : |t| ≤ R := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    unfold motion a R
    exact abs_le.mpr ⟨by linarith [hmin y hy],by linarith [hmax y hy]⟩
  have hm (t) (ht : t ∈ T) : 0 < p t := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    rw [hp]
    exact finite_mass hS y hy
  have ho (t) (ht : t ∉ T) : p t = 0 := by
    apply mass_off
    rw [hS]
    intro he
    exact ht (Finset.mem_image.mpr ⟨t+a,he,by unfold motion; ring⟩)
  have ht : ∑ t ∈ T, p t = 1 := by
    rw [Finset.sum_image (motion_injective (-a) (Or.inl rfl)).injOn]
    simp only [hp,full_mass hS]
  refine ⟨⟨T,p,R,half_pos (sub_pos.mpr huv),hL,hR,hb,hm,ho,ht⟩,⟨a,fun y => ?_⟩,fun s => ?_⟩
  · change mass μ (y-a+a) = mass μ y
    rw [sub_add_cancel]
  rw [mmse_block (finite_second hμ) hS (finite_mass hS)]
  exact block_motion (b:=-a) (v:=p) (finite_mass hS) (Or.inl rfl) (fun y _ => hp y) s

lemma Realizes.congruent_of_same (hμ : μ.support.Finite) (hν : ν.support.Finite)
    (ha : Realizes μ A) (hb : Realizes ν B) (h : A.same B) : congruent μ ν := by
  obtain ⟨a,ha⟩ := ha.1
  obtain ⟨b,hb⟩ := hb.1
  rcases h with h|h
  · apply finite_transport hμ.coe_toFinset.symm hν.coe_toFinset.symm (b:=b-a) (Or.inl rfl)
    intro x _
    rw [← ha,← hb,h,show motion (b-a) 1 x-b=x-a by unfold motion; ring]
  apply finite_transport hμ.coe_toFinset.symm hν.coe_toFinset.symm (b:=b+a) (Or.inr rfl)
  intro x _
  rw [← ha,← hb,h,show motion (b+a) (-1) x-b=-(x-a) by unfold motion; ring]

end Low

end MMSE
