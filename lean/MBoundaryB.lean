import MReposition

/-! # Universal sharpness at the longest adjacent gap -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C q p : ℝ} {e f : ℝ × ℝ}
variable {F H : Finset (ℝ × ℝ)}

variable (hfX : μ.support.Finite)
    (haX : Set.InjOn (fun x => μ.real {x}) μ.support)
    (hlX : Set.InjOn (fun e : ℝ × ℝ =>
      (e.2-e.1,|Real.log (μ.real {e.1}/μ.real {e.2})|))
      {e | e.1 ∈ μ.support ∧ e.2 ∈ μ.support ∧ e.1 < e.2 ∧
        ∀ t ∈ μ.support, e.1 < t → t < e.2 → False})
include hfX haX hlX

/-- Increase any longest gap by any positive amount. Genericity survives and
the full curve stays within the error allowed at the critical exponent. -/
theorem boundary_B (hl : l ∈ μ.support) (hr : r ∈ μ.support) (ho : l < r)
    (ha : ∀ x ∈ μ.support, l < x → x < r → False)
    (hg : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x < y →
      (∀ z ∈ μ.support, x < z → z < y → False) → y-x ≤ r-l) (ht : 0 < t) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ν = μ.map (fun x => if x ≤ l then x else x+t) ∧
      ν.support.Finite ∧ Set.InjOn (fun x => ν.real {x}) ν.support ∧
      Set.InjOn (fun e : ℝ × ℝ => (e.2-e.1,|Real.log (ν.real {e.1}/ν.real {e.2})|))
        {e | e.1 ∈ ν.support ∧ e.2 ∈ ν.support ∧ e.1 < e.2 ∧
          ∀ z ∈ ν.support, e.1 < z → z < e.2 → False} ∧
      (¬∃ b c : ℝ, (c = 1 ∨ c = -1) ∧ ν = μ.map (fun x => b+c*x)) ∧
      let f := (fun s : ℝ => ∫ ω : ℝ × ℝ, (ω.1-(μ.prod (gaussianReal 0 1))[Prod.fst | MeasurableSpace.comap
        (fun w : ℝ × ℝ => √s*w.1+w.2) inferInstance] ω)^2 ∂(μ.prod (gaussianReal 0 1)))
      let g := (fun s : ℝ => ∫ ω : ℝ × ℝ, (ω.1-(ν.prod (gaussianReal 0 1))[Prod.fst | MeasurableSpace.comap
        (fun w : ℝ × ℝ => √s*w.1+w.2) inferInstance] ω)^2 ∂(ν.prod (gaussianReal 0 1)))
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ 0, |f s-g s| ≤ C*Real.exp (-s*((r-l)^2/8)) := by
  have G : Generic μ := ⟨hfX,haX,hlX⟩
  have he : (l,r) ∈ adjacent μ := ⟨hl,hr,ho,ha⟩
  obtain ⟨ν,hν,H,hb,hn,C,hC,h⟩ := G.at_boundary he ht
    (fun f hf => hg _ hf.1 _ hf.2.1 hf.2.2.1 hf.2.2.2)
  haveI := hν
  refine ⟨ν,hν,hb,H.finite,H.atoms,H.labels,hn,C,hC,fun s hs => ?_⟩
  have hu := h s hs
  rw [←((canonical (finite_second hfX)).formula s).2,
    ←((canonical (finite_second H.finite)).formula s).2] at hu
  exact hu


end MMSE
