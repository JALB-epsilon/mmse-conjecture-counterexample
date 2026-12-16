import ZGEndpoints

/-! # Even denominators and poles of the endpoint losses -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

open Metric
namespace Low

namespace Model

open PoleWork

variable {A B : Model} {S : Set ℂ} {U V W : TraceRow} {f g P Q : ℂ → ℂ}
  {w : ℂ} {n : ℕ}

private structure Ratio (S : Set ℂ) (f : ℂ → ℂ) where
  N : ℂ → ℂ
  D : ℂ → ℂ
  num : Differentiable ℂ N
  den : Differentiable ℂ D
  even : ∀ z, D (-z) = D z
  valid : ∀ z ∈ S, D z ≠ 0
  eq : ∀ z ∈ S, f z = N z / D z

/-- Reflection exchanges the two denominator factors. -/
private def paired (h : A.Valid S) (n : ℕ) (hp : Differentiable ℂ P)
    (hq : Differentiable ℂ Q)
    (hf : ∀ z ∈ S, f z = P z / (A.edge z 0)^n + Q z / (A.mirror.edge z 0)^n) : Ratio S f where
  N z := P z*(A.mirror.edge z 0)^n + Q z*(A.edge z 0)^n
  D z := (A.edge z 0)^n * (A.mirror.edge z 0)^n
  num := (hp.fun_mul ((entire A.mirror 0).fun_pow n)).fun_add
    (hq.fun_mul ((entire A 0).fun_pow n))
  den := ((entire A 0).fun_pow n).fun_mul ((entire A.mirror 0).fun_pow n)
  even := by
    intro z
    rw [←reverse A (-z),neg_neg,reverse A z,mul_comm]
  valid := fun z hz => mul_ne_zero (pow_ne_zero n (h.1 z hz)) (pow_ne_zero n (h.2 z hz))
  eq := by
    intro z hz
    have h1 := h.1 z hz
    have h2 := h.2 z hz
    rw [hf z hz]
    field_simp

private lemma subtract_regular (hp : Pole S w f) (q : Ratio S g) (hq : q.D w ≠ 0) :
    Pole S w (f-g) := by
  obtain ⟨N,D,hN,hD,he,hz,hv,hr,hn⟩ := hp
  refine ⟨fun z => N z*q.D z - q.N z*D z,fun z => D z*q.D z,
    (hN.fun_mul q.den).fun_sub (q.num.fun_mul hD),hD.fun_mul q.den,
    fun z => by simp only [he,q.even],by simp only [hz,zero_mul],
    fun z h => mul_ne_zero (hv z h) (q.valid z h),?_,?_⟩
  · intro z h
    have h1 := hv z h
    have h2 := q.valid z h
    rw [Pi.sub_apply,hr z h,q.eq z h]
    field_simp
  simp only [hz,mul_zero,sub_zero]
  exact mul_ne_zero hn hq

private lemma subtract_multiple (hp : Pole S w f) {c : ℂ} (hc : c ≠ 1)
    (hg : ∀ z ∈ S, g z = c*f z) : Pole S w (f-g) := by
  obtain ⟨N,D,hN,hD,he,hz,hv,hr,hn⟩ := hp
  refine ⟨fun z => (1-c)*N z,D,by fun_prop,hD,he,hz,hv,?_,
    mul_ne_zero (sub_ne_zero.mpr hc.symm) hn⟩
  intro z h
  rw [Pi.sub_apply,hg z h,hr z h]
  ring

private lemma paired_pole (h : A.Valid S) (ha : A.p (-A.R) ≠ A.p A.R) (hn : n ≠ 0)
    (hp : Differentiable ℂ P) (hq : Differentiable ℂ Q) (hw : P A.root ≠ 0)
    (hf : ∀ z ∈ S, f z = P z / (A.edge z 0)^n + Q z / (A.mirror.edge z 0)^n) :
    Pole S A.root f := by
  let q := paired h n hp hq hf
  refine ⟨q.N,q.D,q.num,q.den,q.even,?_,q.valid,q.eq,?_⟩
  · simp [q,paired,vanishes,zero_pow hn]
  simpa [q,paired,vanishes,zero_pow hn] using mul_ne_zero hw (pow_ne_zero n (reverse_ne ha))

private lemma even_pole (h : A.Valid S) (ha : A.p (-A.R) = A.p A.R) (hn : n ≠ 0)
    (hp : Differentiable ℂ P) (hw : P A.root ≠ 0) (hf : ∀ z ∈ S, f z = P z / (A.edge z 0)^n) :
    Pole S A.root f := by
  refine ⟨P,fun z => (A.edge z 0)^n,hp,(entire A 0).fun_pow n,
    fun z => ?_,?_,fun z hz => pow_ne_zero n (h.1 z hz),hf,hw⟩
  · simp only [reverse,equal_rows ha]
  simp only [vanishes,zero_pow hn]

private def outerNum (A : Model) (z : ℂ) :=
  A.edge z 2 * A.edge z 0 - (A.edge z 1)^2

private lemma outer_entire (A : Model) : Differentiable ℂ (outerNum A) :=
  ((entire A 2).fun_mul (entire A 0)).fun_sub ((entire A 1).fun_pow 2)

private lemma outer_ne (A : Model) : outerNum A A.root ≠ 0 := by
  rw [outerNum,vanishes,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (pow_ne_zero _ (slope_ne A))

private lemma outer_eq {z : ℂ} (hz : A.edge z 0 ≠ 0) :
    loss (A.edge z) = outerNum A z / A.edge z 0 := by
  rw [loss,outerNum]
  field_simp

private lemma outer_pair (h : A.Valid S) (z : ℂ) (hz : z ∈ S) :
    A.outerLoss z = outerNum A z / (A.edge z 0)^1 +
      outerNum A.mirror z / (A.mirror.edge z 0)^1 := by
  rw [outerLoss,outer_eq (h.1 z hz),outer_eq (h.2 z hz),pow_one,pow_one]

theorem outer_pole (h : A.Valid S) : Pole S A.root A.outerLoss := by
  by_cases hp : A.p (-A.R) = A.p A.R
  · have hd := outer_entire A
    apply even_pole h hp (n:=1) one_ne_zero (P:=fun z => 2*outerNum A z)
      (by fun_prop) (mul_ne_zero two_ne_zero (outer_ne A))
    intro z hz
    rw [outerLoss,equal_rows hp,outer_eq (h.1 z hz),pow_one]
    ring
  exact paired_pole h hp one_ne_zero (outer_entire A) (outer_entire A.mirror)
    (outer_ne A) (outer_pair h)

/-- Distinct endpoint weights force a pole in the difference, up to reflection. -/
theorem endpoint_pole (h : A.Valid S) (k : B.Valid S) (hr : A.R = B.R)
    (hd : ¬ A.SameEnds B) (hd' : ¬ A.SameEnds B.mirror) :
    Pole S A.root (A.outerLoss-B.outerLoss) := by
  by_cases hz : B.edge A.root 0 = 0
  · obtain ⟨c,hc,hm⟩ := proportional h hr hd hz
    exact subtract_multiple (outer_pole h) hc hm
  by_cases hz' : B.mirror.edge A.root 0 = 0
  · obtain ⟨c,hc,hm⟩ := proportional h (B:=B.mirror) hr hd' hz'
    rw [outer_reverse B] at hm
    exact subtract_multiple (outer_pole h) hc hm
  let q := paired k 1 (outer_entire B) (outer_entire B.mirror) (outer_pair k)
  exact subtract_regular (outer_pole h) q (mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hz'))

private def firstNum (A : Model) (U : TraceRow) (z : ℂ) :=
  U z 2 * (A.edge z 0)^2 - 2*A.edge z 1*U z 1*A.edge z 0 + (A.edge z 1)^2*U z 0

private lemma first_entire (A : Model) (hu : EntireRow U) :
    Differentiable ℂ (firstNum A U) := by
  have h0 := entire A 0
  have h1 := entire A 1
  have u0 := hu 0
  have u1 := hu 1
  have u2 := hu 2
  unfold firstNum
  fun_prop

private lemma first_eq (U : TraceRow) {z : ℂ} (hz : A.edge z 0 ≠ 0) :
    firstLoss (A.edge z) (U z) = firstNum A U z / (A.edge z 0)^2 := by
  rw [firstLoss,firstNum]
  field_simp

private lemma first_ne (hn : U A.root 0 ≠ 0) : firstNum A U A.root ≠ 0 := by
  simpa [firstNum,vanishes] using mul_ne_zero (pow_ne_zero 2 (slope_ne A)) hn

theorem unbalanced_pole (h : A.Valid S) (hp : A.p (-A.R) ≠ A.p A.R)
    (hu : EntireRow U) (hv : EntireRow V) (hn : U A.root 0 ≠ 0) :
    Pole S A.root (fun z => firstLoss (A.edge z) (U z) +
      firstLoss (A.mirror.edge z) (V z)) := by
  apply paired_pole h hp (n:=2) two_ne_zero (first_entire A hu)
    (first_entire A.mirror hv) (first_ne hn)
  intro z hz
  rw [first_eq U (h.1 z hz),first_eq V (h.2 z hz)]

theorem symmetric_pole (h : A.Valid S) (hp : A.p (-A.R) = A.p A.R)
    (hu : EntireRow U) (hn : U A.root 0 ≠ 0) :
    Pole S A.root (fun z => firstLoss (A.edge z) (U z)) :=
  even_pole h hp two_ne_zero (first_entire A hu) (first_ne hn)
    (fun z hz => first_eq U (h.1 z hz))

private def mixedNum (A : Model) (U V W : TraceRow) (z : ℂ) :=
  -2*(A.edge z 0*U z 1 - A.edge z 1*U z 0)*(A.edge z 0*V z 1 - A.edge z 1*V z 0) +
    firstNum A W z * A.edge z 0

private lemma mixed_entire (A : Model) (hu : EntireRow U) (hv : EntireRow V) (hw : EntireRow W) :
    Differentiable ℂ (mixedNum A U V W) := by
  have h0 := entire A 0
  have h1 := entire A 1
  have u0 := hu 0
  have u1 := hu 1
  have v0 := hv 0
  have v1 := hv 1
  have hd := first_entire A hw
  unfold mixedNum
  fun_prop

private lemma mixed_ne (W : TraceRow) (hun : U A.root 0 ≠ 0) (hvn : V A.root 0 ≠ 0) :
    mixedNum A U V W A.root ≠ 0 := by
  simp only [mixedNum,vanishes,zero_mul,zero_sub,mul_zero,add_zero]
  have hn := slope_ne A
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (neg_ne_zero.mpr (mul_ne_zero hn hun))) (neg_ne_zero.mpr (mul_ne_zero hn hvn))

/-- At an equal-endpoint root the mixed term has a nonzero cubic pole coefficient. -/
theorem mixed_pole (h : A.Valid S) (hp : A.p (-A.R) = A.p A.R)
    (hu : EntireRow U) (hv : EntireRow V) (hw : EntireRow W)
    (hun : U A.root 0 ≠ 0) (hvn : V A.root 0 ≠ 0) :
    Pole S A.root (fun z => secondLoss (A.edge z) (U z) (V z) +
      firstLoss (A.edge z) (W z)) := by
  apply even_pole h hp (n:=3) (by decide) (mixed_entire A hu hv hw) (mixed_ne W hun hvn)
  intro z hz
  have he := h.1 z hz
  rw [first_eq W he,secondLoss,mixedNum]
  field_simp

end Model

end Low

end MMSE
