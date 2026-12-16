import HXEdge

/-! # Finite expansion in all remote Gaussian terms -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Horizon

variable {a b c d h B C D H L T s t r x y : ℝ} {m n k j : ℕ} {f g u v : ℝ → ℝ}
  {S : Finset ℝ} {A : ℝ → ℝ → ℝ}

structure Cell where
  Y : Set ℝ
  S : Finset ℝ
  w : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  d : ℝ
  r : ℝ
  hw : ∀ i ∈ S, 0 ≤ w i
  hr : 0 ≤ r

namespace Cell

variable (P : Cell)

def denom (s y : ℝ) := edge P.r P.d (s*y) +
  ∑ i ∈ P.S, P.w i * Real.exp (-s * (P.v i + P.u i*y))

def fee (H a : ℝ) (k : ℕ) (s y : ℝ) := binom P.r P.d H a k s y / P.denom s y

def value (H a : ℝ) (k : ℕ) (s : ℝ) := √s * ∫ y in P.Y, P.fee H a k s y
def base (H a : ℝ) (k : ℕ) (s : ℝ) := √s * ∫ y in P.Y, binom P.r P.d H a k s y
def price := 1 + ∑ i ∈ P.S, P.w i

lemma price_one : 1 ≤ P.price :=
  le_add_of_nonneg_right (Finset.sum_nonneg P.hw)

lemma denom_one (s y : ℝ) : 1 ≤ P.denom s y := by
  refine (edge_one P.hr _ _).trans (le_add_of_nonneg_right ?_)
  exact Finset.sum_nonneg fun i hi => mul_nonneg (P.hw i hi) (Real.exp_pos _).le

lemma denom_pos (s y : ℝ) : 0 < P.denom s y := zero_lt_one.trans_le (P.denom_one s y)

lemma denom_cont (s : ℝ) : Continuous (P.denom s) := by unfold denom edge;fun_prop

lemma fee_bound (H a : ℝ) (k : ℕ) (s y : ℝ) : |P.fee H a k s y| ≤ Q H a s y := by
  have hb : 0 ≤ binom P.r P.d H a k s y :=
    div_nonneg (Real.exp_pos _).le (pow_nonneg (edge_pos P.hr _ _).le k)
  rw [fee,abs_of_nonneg (div_nonneg hb (P.denom_pos _ _).le)]
  exact (div_le_self hb (P.denom_one _ _)).trans (div_le_self
    (Real.exp_pos _).le (one_le_pow₀ (edge_one P.hr _ _)))

lemma fee_int (H a : ℝ) (k : ℕ) (hs : 0 < s) : IntegrableOn (P.fee H a k s) P.Y := by
  have h : Continuous (P.fee H a k s) := (binom_cont P.hr _ _ _ _ _).div
    (P.denom_cont _) (fun y => (P.denom_pos _ y).ne')
  exact ((Q.integrable H a hs).mono' h.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]; exact P.fee_bound _ _ _ _ _)).integrableOn

lemma binom_int (H a : ℝ) (k : ℕ) (hs : 0 < s) :
    IntegrableOn (binom P.r P.d H a k s) P.Y := by
  apply Integrable.integrableOn
  apply (Q.integrable H a hs).mono' (binom_cont P.hr _ _ _ _ _).aestronglyMeasurable
  filter_upwards with y
  have hv : 1 ≤ edge P.r P.d (s*y) ^ k := one_le_pow₀ (edge_one P.hr _ _)
  rw [Real.norm_eq_abs,binom,Q,abs_of_nonneg (div_nonneg (Real.exp_pos _).le (zero_le_one.trans hv))]
  exact div_le_self (Real.exp_pos _).le hv

lemma fee_step (H a : ℝ) (k : ℕ) (s y : ℝ) :
    P.fee H a k s y = binom P.r P.d H a (k+1) s y -
    ∑ i ∈ P.S, P.w i * P.fee (H+P.v i) (a+P.u i) (k+1) s y := by
  let b := binom P.r P.d H a (k+1) s y
  let e := edge P.r P.d (s*y)
  let w := fun i => P.w i * Real.exp (-s * (P.v i + P.u i*y))
  have he : e ≠ 0 := (edge_pos P.hr _ _).ne'
  have heq (i : ℝ) : P.w i * P.fee (H+P.v i) (a+P.u i) (k+1) s y =
      w i * (b / P.denom s y) := by
    have hq : Q (H+P.v i) (a+P.u i) s y =
        Q H a s y * Real.exp (-s * (P.v i + P.u i*y)) := by
      rw [Q,Q,←Real.exp_add];unfold quad;congr 1;ring
    dsimp only [w,b,fee,binom]
    rw [hq]; ring
  have hb : binom P.r P.d H a k s y = b*e := by
    change Q H a s y / e^k = Q H a s y / e^(k+1) * e
    rw [pow_succ,←div_div,div_mul_cancel₀ _ he]
  simp only [heq,←Finset.sum_mul]
  rw [fee,hb]
  have hn := (P.denom_pos s y).ne'
  field_simp
  dsimp only [denom,e,w]
  ring

lemma value_step (H a : ℝ) (k : ℕ) (hs : 0 < s) :
    P.value H a k s = P.base H a (k+1) s -
      ∑ i ∈ P.S, P.w i * P.value (H+P.v i) (a+P.u i) (k+1) s := by
  let F := fun i y => P.w i * P.fee (H+P.v i) (a+P.u i) (k+1) s y
  have hF (i) (_ : i ∈ P.S) : IntegrableOn (F i) P.Y := (P.fee_int _ _ _ hs).const_mul _
  have hsum : IntegrableOn (fun y => ∑ i ∈ P.S, F i y) P.Y := integrable_finset_sum _ hF
  have he : P.fee H a k s = fun y =>
      binom P.r P.d H a (k+1) s y - ∑ i ∈ P.S, F i y := funext (P.fee_step _ _ _ _)
  unfold value base
  rw [he,integral_sub (P.binom_int _ _ _ hs) hsum,integral_finset_sum _ hF,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by dsimp only [F];rw [integral_const_mul,mul_left_comm]
lemma finish (h : Approx 0 B (fun s => √s * ∫ y in P.Y, Q (H-T) a s y))
    (hb : 0 ≤ B) (k : ℕ) :
    Approx T (2*B) (P.value H a k) := by
  apply Approx.error (by positivity)
  intro s h1
  have hs := zero_lt_one.trans_le h1
  have hq : (∫ y in P.Y, Q H a s y) =
      Real.exp (-s*T) * ∫ y in P.Y, Q (H-T) a s y := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [Q,Q,←Real.exp_add];unfold quad;congr 1;ring
  have hv : |∫ y in P.Y, P.fee H a k s y| ≤ ∫ y in P.Y, Q H a s y := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (Q.integrable _ _ hs).integrableOn
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact P.fee_bound _ _ _ _ _)
  rw [value,abs_mul,abs_of_pos (Real.sqrt_pos.mpr hs)]
  apply (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans
  rw [hq,mul_left_comm,mul_comm (2*B)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.bound h1)) (Real.exp_pos _).le

lemma unfold_budget {G : ℕ → ℝ → ℝ → Prop}
    (hb : 0 ≤ B)
    (hnext : ∀ k < m, ∀ H a, G k H a → ∀ i ∈ P.S, G (k+1) (H+P.v i) (a+P.u i))
    (hbase : ∀ k < m, ∀ H a, G k H a → Approx T B (P.base H a (k+1)))
    (hlast : ∀ H a, G m H a → Approx T B (P.value H a m))
    (hn : k+n = m) (h : G k H a) : Approx T (B*P.price^n) (P.value H a k) := by
  induction n generalizing k H a with
  | zero =>
    simp only [Nat.add_zero] at hn
    subst k
    simpa using hlast H a h
  | succ n ih =>
    have hk : k < m := by omega
    have he (i : ℝ) (hi : i ∈ P.S) :
        Approx T (P.w i * (B*P.price^n))
          (fun s => P.w i * P.value (H+P.v i) (a+P.u i) (k+1) s) := by
      simpa only [abs_of_nonneg (P.hw i hi)] using
        (ih (k:=k+1) (by omega) (hnext k hk H a h i hi)).scale (P.w i)
    have hs := Approx.sum (I:=P.S)
      (F:=fun i s => P.w i * P.value (H+P.v i) (a+P.u i) (k+1) s)
      (cost:=fun i => P.w i * (B*P.price^n)) he
    have hh := (hbase k hk H a h).sub hs
    refine (hh.congr (g:=P.value H a k)
      (fun s h1 => (P.value_step _ _ _ (zero_lt_one.trans_le h1)).symm)).mono le_rfl ?_
    rw [←Finset.sum_mul, pow_succ]
    have hB : B ≤ B*P.price^n := le_mul_of_one_le_right hb (one_le_pow₀ P.price_one)
    exact (add_le_add_left hB _).trans_eq (by unfold price; ring)
lemma recursive_expansion {G : ℕ → ℝ → ℝ → Prop} (hd : 0 < d) (hC : 1 ≤ C)
    (h0 : G 0 H a)
    (hnext : ∀ k, ∀ H a, G k H a → ∀ i ∈ P.S, G (k+1) (H+P.v i) (a+P.u i))
    (hbase : ∀ m : ℕ, ∀ k < m, ∀ H a, G k H a →
      Approx (m*d) (C^(m+1)) (P.base H a (k+1)))
    (hlast : ∀ m : ℕ, ∀ H a, G m H a → Approx (m*d) (C^(m+1)) (P.value H a m)) :
    Expand (P.value H a 0) := by
  refine ⟨d,hd,C*P.price,one_le_mul_of_one_le_of_one_le hC P.price_one,fun m => ?_⟩
  have hcn : 0 ≤ C := zero_le_one.trans hC
  have he := P.unfold_budget (G:=G) (pow_nonneg hcn (m+1)) (fun k _ => hnext k)
    (hbase m) (hlast m) (zero_add m) h0
  rw [mul_pow]
  exact he.mono le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ P.price_one (Nat.le_succ m)) (by positivity))
end Cell

end Horizon

end MMSE
