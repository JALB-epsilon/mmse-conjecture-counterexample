import NMGuard

/-! # Uniform coefficient bounds near a real signal level -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.SamplingLaw.Mix
open Component

variable {n : ℕ} (A : Mix n) {a : ℝ}

structure Bounds (s : ℂ) (B C : ℝ) : Prop where
  pos : ∀ i, 0 < (den (A.b i) s).re
  quad_re : ∀ i, (quad (A.b i) s).re ≤ B
  quad_norm : ∀ i, ‖2 * quad (A.b i) s‖ ≤ C
  lin_norm : ∀ i, ‖linear (A.b i) (A.x i) s‖ ≤ C
  free_norm : ∀ i, ‖free (A.b i) (A.x i) s‖ ≤ C

private lemma slack {T : ℝ} (h : 2*a*T < 1) :
    ∃ δ : ℝ, 0 < δ ∧ 2*a*(T+3*δ) < 1 := by
  have hc : ContinuousAt (fun u : ℝ => 2*a*(T+3*u)) 0 := by fun_prop
  have ht : ∀ᶠ u in 𝓝 (0:ℝ), 2*a*(T+3*u) < 1 :=
    hc.eventually_lt continuousAt_const (by simpa using h)
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  exact (hu.and (ht.filter_mono nhdsWithin_le_nhds)).exists

theorem bounds_eventually (ha : 0 ≤ a) :
    ∃ B C δ : ℝ, 0 ≤ B ∧ 0 < C ∧ 0 < δ ∧ 2*a*(B+2*δ) < 1 ∧
      ∀ᶠ s in 𝓝 (a:ℂ), A.Bounds s B C := by
  haveI := A.nonempty
  obtain ⟨k,hk⟩ := A.leading 1
  let T := (quad (A.b k) a).re
  have hT : 0 ≤ T := quad_nonneg ha _
  obtain ⟨δ,hδ,hgap⟩ := slack (quad_gap ha (A.b k))
  let M (s : ℂ) (i : Fin n) := ‖2 * quad (A.b i) s‖ + ‖linear (A.b i) (A.x i) s‖ +
    ‖free (A.b i) (A.x i) s‖
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (M a) Finset.univ_nonempty
  let C := M a j + 1
  have hC : 0 < C := by unfold C M; positivity
  refine ⟨T+δ,C,δ,by positivity,hC,hδ,by change 2*a*(T+3*δ) < 1 at hgap; linarith,?_⟩
  have ht : ∀ᶠ s in 𝓝 (a:ℂ), ∀ i, 0 < (den (A.b i) s).re ∧
      (quad (A.b i) s).re < T + δ ∧ M s i < C := by
    apply eventually_all.mpr
    intro i
    have hd := den_pos (A.b i) ha
    have hd' := Complex.continuous_re.continuousAt.comp (den_analytic (A.b i) (a:ℂ)).continuousAt
    have hq := (quad_analytic hd).continuousAt
    have hm : ContinuousAt (fun s => M s i) (a:ℂ) :=
      (((continuousAt_const.mul hq).norm).add
        (linear_analytic hd (A.x i)).continuousAt.norm).add
          (free_analytic hd (A.x i)).continuousAt.norm
    exact (continuousAt_const.eventually_lt hd' hd).and
      (((Complex.continuous_re.continuousAt.comp hq).eventually_lt continuousAt_const
        ((quad_mono ha (hk.variance i)).trans_lt (lt_add_of_pos_right _ hδ))).and
        (hm.eventually_lt continuousAt_const
          ((hj i (Finset.mem_univ _)).trans_lt (lt_add_of_pos_right _ one_pos))))
  filter_upwards [ht] with s hs
  refine ⟨fun i => (hs i).1,fun i => (hs i).2.1.le,?_,?_,?_⟩ <;>
    intro i <;> have hi := (hs i).2.2 <;> unfold M at hi <;>
    linarith [norm_nonneg (2 * quad (A.b i) s),norm_nonneg (linear (A.b i) (A.x i) s),
      norm_nonneg (free (A.b i) (A.x i) s)]

end MMSE.SamplingLaw.Mix
