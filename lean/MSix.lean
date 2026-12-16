import MResidual

/-! # Two uniform six-point laws with identical two-site contributions -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r P Q W : ℝ}
  {m n i j k : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}

def orderX : Finset ℝ := {0,5,12,21,27,35}
def orderY : Finset ℝ := {0,5,13,19,28,35}
def sixth (_ : ℝ) : ℝ := 1/6

lemma sixth_pos (S : Finset ℝ) : ∀ x ∈ S, 0 < sixth x := by
  intros
  norm_num [sixth]

set_option maxHeartbeats 1600000 in
lemma linksX : links orderX = {(0,5),(5,12),(12,21),(21,27),(27,35)} := by
  ext ⟨l,r⟩
  rw [link_order]
  simp only [orderX,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨hl,hr,h,q⟩
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at *
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

set_option maxHeartbeats 1600000 in
lemma largeX : LargerProducts orderX 35 (fun e => e ≠ (0,12)) := by
  simp only [LargerProducts,orderX,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  norm_num

set_option maxHeartbeats 1600000 in
lemma largeY : LargerProducts orderY 35 (fun _ => True) := by
  simp only [LargerProducts,orderY,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  norm_num

set_option maxHeartbeats 1600000 in
lemma linksY : links orderY = {(0,5),(5,13),(13,19),(19,28),(28,35)} := by
  ext ⟨l,r⟩
  rw [link_order]
  simp only [orderY,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨hl,hr,h,q⟩
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at *
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num


lemma six_adjacent (s : ℝ) : adjacentPart orderX sixth s = adjacentPart orderY sixth s := by
  rw [adjacentPart,adjacentPart,linksX,linksY]
  norm_num [Finset.sum_insert,chord,tilt,extent,sixth]
  ring

lemma six_limit :
    Tendsto (fun s => Real.exp (35*s)*(blockMM orderX sixth s-blockMM orderY sixth s))
      atTop (𝓝 (35/3)) := by
  have h0 : ((0,12) : ℝ × ℝ) ∈ spans orderX := by norm_num [span_iff,orderX]
  have hm : middle orderX (0,12) = {5} := by
    norm_num [middle,orderX,Finset.filter_insert,Finset.filter_singleton]
  have hx := residual_triple (sixth_pos _) h0 hm (by norm_num [BalancedGaps])
    (by norm_num) largeX
  have hy := residual_small (sixth_pos _) largeY
  have ht := hx.sub hy
  have ht' : sixth (0,12).1*sixth (0,12).2/sixth 5*(2*(5-(0,12).1)*((0,12).2-5))-0 = 35 / 3 := by
    change (1:ℝ)/6*(1/6)/(1/6)*(2*(5-0)*(12-5))-0 = 35/3
    norm_num
  rw [ht'] at ht
  refine ht.congr fun s => ?_
  rw [six_adjacent, mul_comm 35 s]
  ring

lemma six_channel (S : Finset ℝ) (hn : ∑ x ∈ S, sixth x = 1) :
    curve ((atomic S sixth).prod noise) Prod.fst Prod.snd = blockMM S sixth := by
  haveI := atomic_prob (sixth_pos S) hn
  have hi := finite_second (μ:=atomic S sixth)
    (by rw [atomic_support (sixth_pos S)]; exact S.finite_toSet)
  exact funext fun s => ((canonical hi).formula s).2.trans (atomic_mmse (sixth_pos S) hn s)

/-- Equal means, variances and neighboring spacings can hide a discrepancy
at a strictly deeper exponential scale. -/
theorem gap_order_example :
    let X : Finset ℝ := {0,5,12,21,27,35}
    let Y : Finset ℝ := {0,5,13,19,28,35}
    let μ := ∑ x ∈ X, ENNReal.ofReal (1/6) • Measure.dirac x
    let ν := ∑ y ∈ Y, ENNReal.ofReal (1/6) • Measure.dirac y
    let f := (fun s : ℝ => ∫ ω : ℝ × ℝ, (ω.1-(μ.prod (gaussianReal 0 1))[Prod.fst | MeasurableSpace.comap
        (fun w : ℝ × ℝ => √s*w.1+w.2) inferInstance] ω)^2 ∂(μ.prod (gaussianReal 0 1)))
    let g := (fun s : ℝ => ∫ ω : ℝ × ℝ, (ω.1-(ν.prod (gaussianReal 0 1))[Prod.fst | MeasurableSpace.comap
        (fun w : ℝ × ℝ => √s*w.1+w.2) inferInstance] ω)^2 ∂(ν.prod (gaussianReal 0 1)))
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    (∑ x ∈ X, x) = (∑ y ∈ Y, y) ∧ (∑ x ∈ X, x^2) = (∑ y ∈ Y, y^2) ∧
    Tendsto (fun s => Real.exp (35*s)*(f s-g s)) atTop (𝓝 (35/3)) := by
  have hx : ∑ x ∈ orderX, sixth x = 1 := by norm_num [orderX,sixth,Finset.sum_insert]; rfl
  have hy : ∑ x ∈ orderY, sixth x = 1 := by norm_num [orderY,sixth,Finset.sum_insert]; rfl
  refine ⟨atomic_prob (sixth_pos orderX) hx,atomic_prob (sixth_pos orderY) hy,?_,?_,?_⟩
  · norm_num [Finset.sum_insert]
  · norm_num [Finset.sum_insert]
  change Tendsto (fun s => Real.exp (35*s)*(
    curve ((atomic orderX sixth).prod noise) Prod.fst Prod.snd s -
    curve ((atomic orderY sixth).prod noise) Prod.fst Prod.snd s)) atTop (𝓝 (35/3))
  rw [six_channel _ hx,six_channel _ hy]
  exact six_limit

end MMSE
