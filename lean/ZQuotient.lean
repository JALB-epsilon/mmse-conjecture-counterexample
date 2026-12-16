import ZFast

/-! # Exact divided differences of the posterior loss -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {S : Set ℂ} {a b c d t L : ℝ} {i k n : ℕ}
  {f g h : ℝ → ℂ → ℂ} {u v w : ℂ → ℂ} {z : ℂ}
  {X Y U V : Track} {P Q J K : TraceRow} {A B : Model}

def slopeAt (X : Row) := X 1 / X 0

lemma slopeAt_mul {X : Row} (hx : X 0 ≠ 0) : slopeAt X*X 0 = X 1 :=
  div_mul_cancel₀ _ hx

lemma slopeAt_diff {x y : Row} (hx : x 0 ≠ 0) (hy : y 0 ≠ 0) (f : ℂ) :
    f*(slopeAt x-slopeAt y) = (f*(x-y) 1-slopeAt y*(f*(x-y) 0))/x 0 := by
  apply (eq_div_iff hx).mpr
  simp only [Pi.sub_apply]
  linear_combination f*slopeAt_mul hx - f*slopeAt_mul hy

lemma loss_formula (x : Row) : loss x = x 2 - slopeAt x*x 1 := by
  unfold loss slopeAt
  rw [div_mul_eq_mul_div,pow_two]

lemma loss_diff {x y : Row} (hx : x 0 ≠ 0) (hy : y 0 ≠ 0) (f : ℂ) :
    f*(loss x-loss y) = f*(x-y) 2 - (slopeAt x + slopeAt y)*(f*(x-y) 1)
       + slopeAt x*slopeAt y*(f*(x-y) 0) := by
  simp only [loss_formula,Pi.sub_apply]
  linear_combination -f*slopeAt y*slopeAt_mul hx + f*slopeAt x*slopeAt_mul hy

namespace Tracks

lemma coord (hx : Tracks S 0 X P) (i : ℕ) :
    Rapid S (fun t z => X t z i) (fun z => P z i) := by
  simpa only [fac_zero,one_mul] using hx i

lemma value (hx : Tracks S 0 X P) (hs : IsCompact S) (hn : ∀ z ∈ S, P z 0 ≠ 0) :
    Rapid S (fun t z => loss (X t z)) (fun z => loss (P z)) :=
  (hx.coord 2).sub (((hx.coord 1).sq hs).div (hx.coord 0) hs hn)

lemma slope (hx : Tracks S 0 X P) (hs : IsCompact S) (hn : ∀ z ∈ S, P z 0 ≠ 0) :
    Rapid S (fun t z => slopeAt (X t z)) (fun z => slopeAt (P z)) :=
  (hx.coord 1).div (hx.coord 0) hs hn

lemma slope_diff (hx : Tracks S 0 X P) (hy : Tracks S 0 Y P)
    (hs : IsCompact S) (hn : ∀ z ∈ S, P z 0 ≠ 0)
    (hu : Tracks S a (X-Y) J) :
    Rapid S (fun t z => fac a t*(slopeAt (X t z)-slopeAt (Y t z)))
      (fun z => (J z 1-slopeAt (P z)*J z 0)/P z 0) := by
  have h := ((hu 1).sub ((hy.slope hs hn).mul (hu 0) hs)).div (hx.coord 0) hs hn
  refine h.congr ?_ (fun _ _ => rfl)
  filter_upwards [(hx.coord 0).nonzero hs hn,(hy.coord 0).nonzero hs hn] with t ht ht' z hz
  exact (slopeAt_diff (x:=X t z) (y:=Y t z) (ht z hz) (ht' z hz) _).symm

lemma value_diff (hx : Tracks S 0 X P) (hy : Tracks S 0 Y P)
    (hs : IsCompact S) (hn : ∀ z ∈ S, P z 0 ≠ 0)
    (hu : Tracks S a (X-Y) J) :
    Rapid S (fun t z => fac a t*(loss (X t z)-loss (Y t z)))
      (fun z => firstLoss (P z) (J z)) := by
  have f := hx.slope hs hn
  have g := hy.slope hs hn
  have h := ((hu 2).sub ((f.add g).mul (hu 1) hs)).add ((f.mul g hs).mul (hu 0) hs)
  refine h.congr ?_ ?_
  · filter_upwards [(hx.coord 0).nonzero hs hn,(hy.coord 0).nonzero hs hn] with t ht ht' z hz
    exact (loss_diff (x:=X t z) (y:=Y t z) (ht z hz) (ht' z hz) _).symm
  · intro z _
    unfold firstLoss slopeAt
    ring

lemma residual (hx : Tracks S 0 X P) (hy : Tracks S 0 Y P)
    (hu : Tracks S 0 U P) : Tracks S 0 (X+Y-U) P := by
  intro n
  refine (((hx n).add (hy n)).sub (hu n)).congr (Eventually.of_forall ?_) ?_
  · intro t z _
    simp only [Pi.sub_apply,Pi.add_apply,fac_zero,one_mul]
  · intro z _
    ring

end Tracks

end Low

end MMSE
