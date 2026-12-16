import UJShape

/-! # Uniform limit for the normalized steepest-descent segment -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)

variable {ι : Type*} {l : Filter ι} {n : ι → ℝ} {ξ : ι → ℂ}

lemma scaled_limit (hn : Tendsto n l atTop)
    (ha : Tendsto (fun i => args (n i) (ξ i)) l (𝓝 origin))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun i => scaled (n i) (ξ i) t) l (𝓝 (shape t origin 0)) := by
  have hs : Tendsto (fun i => √(n i)) l atTop := Real.tendsto_sqrt_atTop.comp hn
  have hr := hs.const_div_atTop t
  have hc := (shape_cont t).tendsto.comp (ha.prodMk_nhds hr)
  obtain ⟨δ,_,hd⟩ := steep_near
  refine hc.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),ha.eventually hd,
    (hs.const_mul_atTop span_pos).eventually (eventually_ge_atTop t)] with i hi hw hb
  exact (scaled_eq hi hw ⟨ht,hb⟩).symm

theorem segment_limit [l.IsCountablyGenerated] (hn : Tendsto n l atTop)
    (ha : Tendsto (fun i => args (n i) (ξ i)) l (𝓝 origin)) :
    Tendsto (fun i => normal (n i) (ξ i) * segment (n i) (ξ i)) l (𝓝 amplitude) := by
  obtain ⟨δ,hδ,hd⟩ := steep_near
  obtain ⟨C,hC⟩ := W_bound
  have hp := hn.eventually (eventually_gt_atTop 0)
  have hi : Tendsto (fun i => ∫ t in Ioi (0:ℝ), scaled (n i) (ξ i) t)
      l (𝓝 (∫ t in Ioi (0:ℝ), shape t origin 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun i => scaled (n i) (ξ i)) (fun t => (C^2*2)*quad δ t) ?_ ?_
      ((quad_int hδ).const_mul _) ?_
    · filter_upwards [hp,hn.eventually eventually_disk] with i hi hD
      exact (hD.scaled_meas hi _).restrict
    · filter_upwards [hp,ha.eventually hd] with i hi hw
      exact ae_of_all _ (scaled_bound hi hw hC)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => scaled_limit hn ha t ht
  exact (hi.const_mul direction).congr' (hp.mono fun i hi => (scaled_integral hi _).symm)

end MMSE.Inverse.Mellin
