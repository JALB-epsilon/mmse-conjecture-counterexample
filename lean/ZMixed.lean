import ZQuotient

/-! # The two orders of cancellation for reflected inputs -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

variable {S : Set ℂ} {a b c d t L : ℝ} {i k n : ℕ}
  {f g h : ℝ → ℂ → ℂ} {u v w : ℂ → ℂ} {z : ℂ}
  {X Y U V : Track} {P Q J K : TraceRow} {A B : Model}


lemma mixed_loss_diff {x y u v : Row} (hx : x 0 ≠ 0) (hy : y 0 ≠ 0)
    (hu : u 0 ≠ 0) (hv : v 0 ≠ 0) (he : x-y = u-v) (p q : ℂ) :
    p*q*(loss x+loss v-(loss y+loss u)) =
      ((q*(slopeAt x-slopeAt u))*slopeAt y + slopeAt u*(q*(slopeAt y-slopeAt v))) *
          (p*(x-y) 0) -
      (q*(slopeAt x-slopeAt u)+q*(slopeAt y-slopeAt v))*(p*(x-y) 1) := by
  have h1 := loss_diff hx hy p
  have h2 := loss_diff hu hv p
  rw [←he] at h2
  linear_combination q*h1 - q*h2

lemma mixed_endpoint {P U V : Row} (hn : P 0 ≠ 0) :
    let h := (V 1-slopeAt P*V 0)/P 0
    (h*slopeAt P+slopeAt P*h)*U 0-(h+h)*U 1 = secondLoss P U V := by
  dsimp only [slopeAt,secondLoss]
  field_simp
  ring

theorem Tracks.mixed (hx : Tracks S 0 X P) (hy : Tracks S 0 Y P)
    (hu : Tracks S 0 U P) (hv : Tracks S 0 V P)
    (hs : IsCompact S) (hn : ∀ z ∈ S, P z 0 ≠ 0)
    (he : X-Y = U-V) (h1 : Tracks S a (X-Y) J) (h2 : Tracks S b (X-U) K) :
    Rapid S (fun t z => fac (a+b) t *
      (loss (X t z)+loss (V t z)-(loss (Y t z)+loss (U t z))))
      (fun z => secondLoss (P z) (J z) (K z)) := by
  have h3 : Tracks S b (Y-V) K := by
    rwa [show Y-V = X-U by linear_combination -he]
  have h4 := hx.slope_diff hu hs hn h2
  have h5 := hy.slope_diff hv hs hn h3
  have h6 := (h4.mul (hy.slope hs hn) hs).add ((hu.slope hs hn).mul h5 hs)
  have h := (h6.mul (h1 0) hs).sub ((h4.add h5).mul (h1 1) hs)
  refine h.congr ?_ (fun z hz => mixed_endpoint (hn z hz))
  filter_upwards [(hx.coord 0).nonzero hs hn,(hy.coord 0).nonzero hs hn,
    (hu.coord 0).nonzero hs hn,(hv.coord 0).nonzero hs hn] with t ht ht' hu' hv' z hz
  rw [←fac_mul]
  exact (mixed_loss_diff (x:=X t z) (y:=Y t z) (u:=U t z) (v:=V t z)
    (ht z hz) (ht' z hz) (hu' z hz) (hv' z hz) (congrFun (congrFun he t) z) _ _).symm

lemma Rapid.at_lower (hf : Rapid S (fun t z => fac a t * f t z) u) (hs : IsCompact S)
    (h : b < a) : Rapid S (fun t z => fac b t * f t z) (fun _ => 0) := by
  apply (hf.shrink hs h).change_path
  intro t z
  rw [←mul_assoc,fac_mul,sub_add_cancel]


lemma Rapid.mixed_sum (hf : Rapid S (fun t z => fac a t * f t z) u)
    (hg : Rapid S (fun t z => fac b t * g t z) v) (hs : IsCompact S) (hc : c ≤ a)
    (hd : c ≤ b) :
    Rapid S (fun t z => fac c t * (f t z+g t z))
       (fun z => (if c = a then u z else 0)+(if c = b then v z else 0)) := by
  have h1 : Rapid S (fun t z => fac c t*f t z) (fun z => if c = a then u z else 0) := by
    rcases hc.eq_or_lt with rfl|ht
    · simpa using hf
    simpa [ht.ne] using Rapid.at_lower (f:=f) hf hs ht
  have h2 : Rapid S (fun t z => fac c t*g t z) (fun z => if c = b then v z else 0) := by
    rcases hd.eq_or_lt with rfl|ht
    · simpa using hg
    simpa [ht.ne] using Rapid.at_lower (f:=g) hg hs ht
  exact (h1.add h2).change_path (fun _ _ => (mul_add _ _ _).symm)

theorem Detects.reject {F : ℂ → ℂ → ℂ} (h : Detects S z F)
    (he : Rapid S (fun t w => fac a t * F (-(t:ℂ)) w) u) (hp : Pole S z u) : False := by
  obtain ⟨N,D,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hp
  exact h₇ (h _ _ _ h₁ h₂ h₃ h₄ h₅ (he.relabel h₆))

lemma Rapid.factor {F : ℂ → ℂ → ℂ}
    (h : Rapid S (fun t w => fac a t * f t w) u)
    (he : ∀ t w, f t w = fac b t * F (-(t:ℂ)) w) :
    Rapid S (fun t w => fac (a+b) t * F (-(t:ℂ)) w) u := by
  apply h.change_path
  intro t w
  rw [he,←mul_assoc,fac_mul]

end Low

end MMSE
