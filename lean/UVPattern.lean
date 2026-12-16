import UVOrdinary

/-! # A central insertion matched by a perturbation of the ordinary sites -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Inverse

namespace LatticeCloud

variable {P Q : Cloud} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}


/-- Replacing a central unit mass while matching the first m moments. -/
def compensation (m : ℕ) (x : ℝ) :=
  (if x = 0 then 1 else 0) - delta m x / delta m 0

lemma compensation_located (hm : 1 ≤ m) : Located (ordinary m) (compensation m) := by
  intro x hx
  by_cases hz : x = 0
  · rw [hz,compensation,if_pos rfl,div_self (delta_ne hm),sub_self]
  have hn : x ∉ nodes m := fun h => hx (Finset.mem_erase.mpr ⟨hz,h⟩)
  rw [compensation,if_neg hz,show delta m x = 0 from if_neg hn,zero_div,sub_self]

def compensatingCloud (m : ℕ) (N : ℝ) :=
  adjust (ordinary m) (compensation m) (tiny (ordinary m) N)

lemma compensation_eventually (hm : 2 ≤ m) :
    ∀ᶠ N : ℝ in atTop, Adjusts (ordinary m) (compensation m) (tiny (ordinary m) N)
      (unitWeight m) := by
  have h : Tendsto (fun N : ℝ => tiny (ordinary m) N * magnitude (ordinary m) (compensation m))
      atTop (𝓝 0) := by
    have h₁ := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [Function.comp_def,tiny] using
      (h₁.const_mul (2*(ordinary m).w 1)).mul_const (magnitude (ordinary m) (compensation m))
  filter_upwards [h.eventually (ge_mem_nhds (half_pos (unitWeight_pos m)))] with N hN
  exact adjusts (compensation_located (by omega)) (unitWeight_pos m)
    (fun _ hx => (ordinary_weight hx).ge) (tiny_pos hm N) hN

lemma compensation_matched (hm : 2 ≤ m) {N : ℝ}
    (h : Adjusts (ordinary m) (compensation m) (tiny (ordinary m) N) (unitWeight m)) :
    (withCenter hm N).Matched (compensatingCloud m N) 0 (m+1) m := by
  refine delta_matched (τ:=tiny (ordinary m) N / delta m 0) (center_sites hm N).subset
    ?_ fun x => ?_
  · rw [compensatingCloud,adjust_sites]
    exact fun _ hx => ordinary_mem hx
  rw [compensatingCloud,h.weight,compensation]
  change (ordinary m).w x + (if x = 0 then tiny (ordinary m) N else 0) - _ = _
  split <;> ring

def makePattern (hm : 2 ≤ m) : Pattern m (m+1) where
  base := ordinary m
  v := compensation m
  left := withCenter hm
  right := compensatingCloud m
  radius := by simp
  unit := ordinary_total m
  spaced := ordinary_spaced m
  pos := ordinary_pos hm
  neg := ordinary_neg m
  pair := (ordinary_weight (ordinary_neg m)).trans (ordinary_weight (ordinary_pos hm)).symm
  outside := fun _ hx => ordinary_outside hx
  bound := fun _ hx => nodes_bound (ordinary_mem hx)
  change := by
    filter_upwards [compensation_eventually hm] with N hN
    have h := compensation_matched hm hN
    exact ⟨rfl,adjust_sites _ _ _,fun _ => rfl,hN.weight,center_total hm N,
      (total_matched (by omega) h).symm.trans (center_total hm N),h⟩


end LatticeCloud


/-- Every order at least two admits a moment-matched central insertion
on the lattice from minus one through m minus one. -/
theorem exists_pattern (m : ℕ) (hm : 2 ≤ m) : ∃ d : ℝ, Nonempty (Pattern m d) :=
  ⟨m+1,⟨LatticeCloud.makePattern hm⟩⟩


end Inverse

end MMSE
