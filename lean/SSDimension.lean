import SSChart
import SPSmooth

/-! # Hausdorff dimension bounds for simultaneous experiments -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Sampling

variable {n m k D : ℕ} {ι : Type*} [Fintype ι] {w x : ι → ℝ}
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open scoped ContDiff
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def collisions (k : ℕ) (U : Set E) (a : E → Param n) (b : E → Param m) :=
  {t : Fin k → ℝ | (∀ i, 0 < t i) ∧ ∃ p ∈ U, (∃ s > 0, read (a p) s ≠ read (b p) s) ∧
     ∀ i, read (a p) (t i) = read (b p) (t i)}

theorem chart_joint : ContDiffOn ℝ ∞ (fun z : Param n × ℝ => read z.1 z.2)
    (domain n ×ˢ Ioi 0) := by
  have h : IsOpen (domain n ×ˢ Ioi (0:ℝ)) := domain_open.prod isOpen_Ioi
  have Hw (i : Fin (n+1)) : ContDiff ℝ ∞ (fun z : Param n × ℝ => weight z.1 i) :=
    (weight_smooth i).comp contDiff_fst
  have Hx (i : Fin (n+1)) : ContDiff ℝ ∞ (fun z : Param n × ℝ => site z.1 i) :=
    (site_smooth i).comp contDiff_fst
  have hs (z : Param n × ℝ) (hz : z ∈ domain n ×ˢ Ioi (0:ℝ)) : 0 < z.2 := hz.2
  have hw (z : Param n × ℝ) (hz : z ∈ domain n ×ˢ Ioi (0:ℝ)) (i : Fin (n+1)) :
      0 < weight z.1 i := hz.1 i
  have hh := eval_joint h (fun i z => weight z.1 i) (fun i z => site z.1 i) Prod.snd
    (fun i => (Hw i).contDiffOn) (fun i => (Hx i).contDiffOn)
    contDiffOn_snd hw hs
  exact hh

omit [FiniteDimensional ℝ E] in
lemma read_diff {U : Set E} {a : E → Param n}
    (ha : ContDiff ℝ ∞ a) (H : ∀ p ∈ U, a p ∈ domain n) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => read (a z.1) z.2) (U ×ˢ Ioi 0) := by
  have h : ContDiff ℝ ∞ (fun z : E × ℝ => (a z.1,z.2)) :=
    (ha.comp contDiff_fst).prodMk contDiff_snd
  have ht : MapsTo (fun z : E × ℝ => (a z.1,z.2)) (U ×ˢ Ioi 0) (domain n ×ˢ Ioi 0) :=
    fun _ hz => ⟨H _ hz.1,hz.2⟩
  have hu := (chart_joint (n:=n)).comp (h.contDiffOn (s := U ×ˢ Ioi 0)) ht
  exact hu

lemma dim_collisions {U : Set E} {a : E → Param n} {b : E → Param m} (ho : IsOpen U)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (H : ∀ p ∈ U, a p ∈ domain n)
    (K : ∀ p ∈ U, b p ∈ domain m) :
    dimH (collisions k U a b) ≤ Module.finrank ℝ E := by
  let F := fun p : E => read (a p) - read (b p)
  have h : ∀ p ∈ U, AnalyticOnNhd ℝ (F p) (Ioi 0) :=
    fun p hp => (analytic (H p hp)).sub (analytic (K p hp))
  have hC : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ Ioi 0) :=
    (read_diff ha H).sub (read_diff hb K)
  have hh : ∀ j : ℕ, ∀ p ∈ U, ∀ s : ℝ, 0 < s →
      ContDiffAt ℝ 1 (fun z : E × ℝ => iteratedDeriv j (F z.1) z.2) (p, s) := by
    intro j p hp s hs
    have hmem : U ×ˢ Ioi (0:ℝ) ∈ 𝓝 (p,s) := (ho.prod isOpen_Ioi).mem_nhds ⟨hp,hs⟩
    exact (smooth_scalar_derivs (hC.contDiffAt hmem) j).of_le (by simp)
  simpa only [collisions,F,Pi.sub_apply,ne_eq,sub_eq_zero] using
    (exceptional_dimH (k:=k) h hh)

/-- Sample vectors admitting an incongruent pair of probability laws with the two
specified bounds on the numbers of atoms. -/
def bad (k n m : ℕ) := {t : Fin k → ℝ | (∀ i, 0 < t i) ∧
  ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    μ.support.Finite ∧ ν.support.Finite ∧ μ.support.ncard ≤ n+1 ∧ ν.support.ncard ≤ m+1 ∧
    ¬congruent μ ν ∧ ∀ i, mmse μ (t i) = mmse ν (t i)}

def bad_fixed (k m : ℕ) (μ : Measure ℝ) := {t : Fin k → ℝ | (∀ i, 0 < t i) ∧
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.support.Finite ∧ ν.support.ncard ≤ m+1 ∧
    ¬congruent μ ν ∧ ∀ i, mmse μ (t i) = mmse ν (t i)}

theorem dim_bad : dimH (bad k n m) ≤ ↑(2*n+2*m) := by
  have h := dim_collisions (k:=k) (domain_open.prod domain_open)
    (a:=@Prod.fst (Param n) (Param m)) (b:=Prod.snd) contDiff_fst contDiff_snd
    (fun _ h => h.1) (fun _ h => h.2)
  rw [Module.finrank_prod,rank,rank] at h
  refine (dimH_mono ?_).trans h
  rintro t ⟨ht,μ,ν,h₁,h₂,hμ,hν,hn,hm,hne,he⟩
  obtain ⟨p,hp,H⟩ := chart hμ hn
  obtain ⟨q,hq,K⟩ := chart hν hm
  exact ⟨ht,(p,q),⟨hp,hq⟩,by simpa only [H,K] using distinct hμ hν hne,
    by simpa only [H,K] using he⟩

theorem dim_bad_fixed (hμ : μ.support.Finite) :
    dimH (bad_fixed k m μ) ≤ ↑(2*m) := by
  obtain ⟨p,hp,H⟩ := chart hμ (Nat.le_succ _)
  have h := dim_collisions (k:=k) (n:=μ.support.ncard) (m:=m)
    domain_open (a:=fun _ => p) (b:=id) contDiff_const contDiff_id
    (fun _ _ => hp) (fun _ h => h)
  rw [rank] at h
  refine (dimH_mono ?_).trans h
  rintro t ⟨ht,ν,h₂,hν,hm,hne,he⟩
  obtain ⟨q,hq,K⟩ := chart hν hm
  exact ⟨ht,q,hq,by simpa only [id,H,K] using distinct hμ hν hne,
    by simpa only [id,H,K] using he⟩


lemma dim_null {S : Set (Fin k → ℝ)} (h : dimH S ≤ ↑D) (hk : D < k) : volume S = 0 := by
  rw [← hausdorffMeasure_pi_real,Fintype.card_fin,← NNReal.coe_natCast]
  apply hausdorffMeasure_of_dimH_lt
  rw [ENNReal.coe_natCast]
  exact h.trans_lt (by exact_mod_cast hk)

theorem simultaneous (hk : 2*n + 2*m < k) :
    ∀ᵐ t : Fin k → ℝ, (∀ i, 0 < t i) →
      ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.support.Finite → ν.support.Finite → μ.support.ncard ≤ n+1 → ν.support.ncard ≤ m+1 →
      (∀ i, mmse μ (t i) = mmse ν (t i)) → congruent μ ν := by
  have h : ∀ᵐ t : Fin k → ℝ, t ∉ bad k n m := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using dim_null dim_bad hk
  filter_upwards [h] with t ht
  intro hp μ ν hμ hν H K a b h'
  by_contra hn
  exact ht ⟨hp,μ,ν,hμ,hν,H,K,a,b,hn,h'⟩

theorem fixed (hμ : μ.support.Finite) (hk : 2*m < k) :
    ∀ᵐ t : Fin k → ℝ, (∀ i, 0 < t i) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν.support.Finite → ν.support.ncard ≤ m+1 →
      (∀ i, mmse μ (t i) = mmse ν (t i)) → congruent μ ν := by
  have h : ∀ᵐ t : Fin k → ℝ, t ∉ bad_fixed k m μ := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using dim_null (dim_bad_fixed hμ) hk
  filter_upwards [h] with t ht
  intro hp ν hν H a h'
  by_contra hn
  exact ht ⟨hp,ν,hν,H,a,hn,h'⟩

end Sampling

end MMSE
