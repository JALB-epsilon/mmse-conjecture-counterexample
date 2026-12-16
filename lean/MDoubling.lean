import MSeparatedBlocks

/-! # Two distant translates approximate the full curve to any prescribed exponential order -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}

lemma doubled_pos (hw : ∀ x ∈ S, 0 < w x) (h : Before S (copyAt S b) d) (hd : 0 < d) :
    ∀ x ∈ S ∪ copyAt S b, 0 < splitWeight S w b x := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · rw [split_original hx]
    exact mul_pos (by norm_num) (hw x hx)
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [split_copy h hd hy]
  exact mul_pos (by norm_num) (hw y hy)

lemma doubled_norm (hw : ∑ x ∈ S, w x = 1) (h : Before S (copyAt S b) d) (hd : 0 < d) :
    ∑ x ∈ S ∪ copyAt S b, splitWeight S w b x = 1 := by
  rw [Finset.sum_union (h.disjoint hd),copyAt,Finset.sum_image
    (motion_injective b (show (1:ℝ) = 1 ∨ (1:ℝ) = -1 from Or.inl rfl)).injOn,
    Finset.sum_congr rfl (fun _ hx => split_original hx w b),
    Finset.sum_congr rfl (fun _ hx => split_copy h hd hx w),
    ←Finset.mul_sum,hw]
  norm_num

lemma doubled_risk (hw : ∀ x ∈ S, 0 < w x) (h : Before S (copyAt S b) d)
    (hd : 0 < d) (s : ℝ) :
    blockMM S (splitWeight S w b) s+blockMM (copyAt S b) (splitWeight S w b) s =
      blockMM S w s := by
  have hp : ∀ x ∈ S, 0 < (1/2:ℝ)*w x := fun x hx => mul_pos (by norm_num) (hw _ hx)
  rw [copyAt,block_motion (w:=fun x => 1/2*w x) hp (Or.inl rfl) (fun x hx => split_copy h hd hx w),
    block_scale hw (by norm_num : (0:ℝ) < 1/2) (fun _ hx => split_original hx _ _),
    block_scale hw (by norm_num : (0:ℝ) < 1/2) (fun _ _ => rfl)]
  ring

lemma doubling (hμ : μ.support = ↑S) (hT : 0 < T) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.support.Finite ∧
      ν.support.ncard = 2*μ.support.ncard ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0,
        0 < mmse ν s-mmse μ s ∧ mmse ν s-mmse μ s ≤ C*Real.exp (-s*T) := by
  let d := √(8*T)
  have hd : 0 < d := by unfold d;positivity
  have ht : T ≤ rate d := by rw [rate,Real.sq_sqrt (by positivity)];linarith
  have hS := support_ne hμ
  obtain ⟨b,h⟩ := copy_far hS d
  have hw := finite_mass hμ
  have hp := doubled_pos hw h hd
  have hn := doubled_norm (full_mass hμ) h hd
  have hv := atomic_support hp
  refine ⟨atomic (S ∪ copyAt S b) (splitWeight S (mass μ) b),atomic_prob hp hn,
    by rw [hv];exact Finset.finite_toSet _,?_,
    distanceBound (splitWeight S (mass μ) b) (Before.cross S (copyAt S b)),distance_nn _ _,fun s hs => ?_⟩
  · rw [hv,hμ,Set.ncard_coe_finset,Set.ncard_coe_finset,Finset.card_union_of_disjoint (h.disjoint hd),
      copyAt,Finset.card_image_of_injective _ (motion_injective b (Or.inl rfl)),two_mul]
  have hi := finite_second (μ:=μ) (by rw [hμ];exact Finset.finite_toSet _)
  have ha := h.bounds hd hp hS (hS.image _) ht hs
  rw [doubled_risk hw h hd] at ha
  rwa [atomic_mmse hp hn,mmse_block hi hμ hw]


end MMSE
