import UZBatch

/-! # Passage from complex Fourier synthesis to a real finite batch -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

open Assembly

/-- Complex inversion supplies real, normalized, moment-matched packets
for the cancellation step. -/
theorem synthesis_of_complex {m : ℕ} {d : ℝ} (p : Pattern m d)
    (ha : ∀ H : ℝ, ∀ᶠ L : ℝ in atTop, ∀ P Q : Cloud, Prepared m L P Q →
      Small (P.profile-Q.profile) (Real.exp (-L)) → ComplexBatch p H L (P.profile-Q.profile))
    (hb : ∀ᶠ N : ℝ in atTop, Small (p.diff N) (Real.exp (N/50000))) :
    Synthesis Small m d := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((packet_family p).and hb)
  filter_upwards [ha H,eventually_ge_atTop (100:ℝ)] with L h hL P Q hp hf
  obtain ⟨n,N,t,w,hn,hN,ht,hw,he⟩ := h P Q hp hf
  have hL' : 1 ≤ L := by linarith only [hL]
  have hh (i : Fin n) := hH (N i) (hN i).1
  have hm (i : Fin n) := (hh i).1.1
  have hP (i : Fin n) := (hh i).1.2 L hL' (hN i).2
  have hs (i : Fin n) := (hh i).2
  obtain ⟨k,A,B,a,y,hB,hY⟩ := realize hL hn hm hP ht hw
  refine ⟨k,A,B,a,y,hB,?_⟩
  rw [hY]
  exact kept_small hL' hn (fun i => (hN i).2) hs hf he

end Inverse

end MMSE
