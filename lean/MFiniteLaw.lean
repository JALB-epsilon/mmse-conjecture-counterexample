import MRemote

/-! # Finite measures specified by their support weights -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}

def atomic (S : Finset ℝ) (w : ℝ → ℝ) := ∑ x ∈ S, ENNReal.ofReal (w x) • Measure.dirac x

lemma atomic_apply (S : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) :
    atomic S w {x} = if x ∈ S then ENNReal.ofReal (w x) else 0 := by
  simp only [atomic,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply,indicator,mem_singleton_iff,Pi.one_apply,mul_ite,mul_one,mul_zero]
  exact Finset.sum_ite_eq' _ _ (fun t => ENNReal.ofReal (w t))

lemma atomic_mass (hx : x ∈ S) (hw : 0 < w x) : mass (atomic S w) x = w x := by
  rw [mass,measureReal_def,atomic_apply,if_pos hx,ENNReal.toReal_ofReal hw.le]

lemma atomic_support (hw : ∀ x ∈ S, 0 < w x) : (atomic S w).support = ↑S := by
  apply Subset.antisymm (Measure.support_subset_of_isClosed S.finite_toSet.isClosed ?_)
  · intro x hx
    by_contra h
    exact (hw x hx).ne ((mass_off h).symm.trans (atomic_mass hx (hw x hx)))
  change atomic S w (S:Set ℝ)ᶜ = 0
  rw [atomic,Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Measure.smul_apply,Measure.dirac_apply,indicator_of_notMem (by simpa using hx)]
  exact smul_zero _

lemma atomic_prob (hw : ∀ x ∈ S, 0 < w x) (hn : ∑ x ∈ S, w x = 1) :
    IsProbabilityMeasure (atomic S w) := by
  constructor
  simp only [atomic,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
    measure_univ,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun x hx => (hw _ hx).le),hn,ENNReal.ofReal_one]

lemma atomic_mmse (hw : ∀ x ∈ S, 0 < w x) (hn : ∑ x ∈ S, w x = 1) (s : ℝ) :
    mmse (atomic S w) s = blockMM S w s := by
  haveI := atomic_prob hw hn
  have h := atomic_support hw
  have hi := finite_second (μ:=atomic S w) (by rw [h];exact S.finite_toSet)
  have h1 (x) (hx : x ∈ S) := atomic_mass hx (hw x hx)
  rw [mmse_block hi h (fun x hx => by rw [h1 x hx];exact hw x hx),
    block_scale hw zero_lt_one (fun x hx => by rw [one_mul,h1 x hx]),one_mul]

lemma finite_mass (h : μ.support = ↑S) (x : ℝ) (hx : x ∈ S) : 0 < mass μ x := by
  have hu : x ∈ μ.support := by rw [h];exact hx
  have ht : (↑(S.erase x) : Set ℝ)ᶜ ∈ 𝓝 x :=
    (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  have hp := (Measure.mem_support_iff_forall x).mp hu _ ht
  refine ENNReal.toReal_pos ((lt_of_lt_of_le hp (measure_mono_ae ?_)).ne') (measure_ne_top _ _)
  filter_upwards [Measure.support_mem_ae (μ:=μ)] with z hz
  rw [h] at hz
  intro hm
  by_contra hn
  exact hm (Finset.mem_erase.mpr ⟨hn,hz⟩)

lemma full_mass (h : μ.support = ↑S) : ∑ x ∈ S, mass μ x = 1 := by
  have ha : μ.restrict ↑S = μ := Measure.restrict_eq_self_of_ae_mem (s:=(S:Set ℝ))
    (by rw [←h];exact Measure.support_mem_ae)
  have he := integral_finset S (fun _ => (1:ℝ)) (integrable_const (μ:=μ) (1:ℝ)).integrableOn
  simpa [ha,mass] using he.symm

lemma support_ne (h : μ.support = ↑S) : S.Nonempty := by
  have hp := Measure.nonempty_support (μ:=μ) (NeZero.ne μ)
  rw [h] at hp
  exact hp


end MMSE
