import MEdges

/-! # Posterior loss of a pair and directed costs -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

def jointLoss (x z p q : ℝ) := p*q/(p+q)*(z-x)^2
def bary (x z p q : ℝ) := (p*x+q*z)/(p+q)
def out (v x : ℝ) := (max (v-x) 0)^2
def into (v x : ℝ) := (max (x-v) 0)^2

lemma split (x v : ℝ) : out v x+into v x = (x-v)^2 := by
  rcases le_total x v with h|h
  · rw [out,into,max_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  rw [out,into,max_eq_right (by linarith),max_eq_left (by linarith)]
  ring

lemma bary_strict (hp : 0 < p) (hq : 0 < q) (hx : x < z) :
    x < bary x z p q ∧ bary x z p q < z := by
  unfold bary
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

lemma pair_identity (hp : 0 < p) (hq : 0 < q) (x z v : ℝ) :
    p*(x-v)^2+q*(z-v)^2 =
      jointLoss x z p q+(p+q)*(bary x z p q-v)^2 := by
  unfold jointLoss bary
  have hx : 0 < p+q := by positivity
  field_simp
  ring

lemma pair_min (hp : 0 < p) (hq : 0 < q) (x z v : ℝ) :
    jointLoss x z p q ≤ p*(x-v)^2+q*(z-v)^2 := by
  rw [pair_identity hp hq]
  exact le_add_of_nonneg_right (by positivity)

lemma pair_tight (hp : 0 < p) (hq : 0 < q) (x z : ℝ) :
    p*(x-bary x z p q)^2+q*(z-bary x z p q)^2 = jointLoss x z p q := by
  simp [pair_identity hp hq]

lemma directed (hp : 0 < p) (hq : 0 < q) (hx : x < z) (v : ℝ) :
    jointLoss x z p q ≤ p*out v x+q*into v z ∧
    (p*out v x+q*into v z ≤ jointLoss x z p q → x < v ∧ v < z) := by
  rcases lt_or_ge x v with hl|hl
  · rw [out,max_eq_left (by linarith)]
    rcases lt_or_ge v z with hr|hr
    · rw [into,max_eq_left (by linarith),sub_sq_comm v x]
      exact ⟨pair_min hp hq x z v,fun _ => ⟨hl,hr⟩⟩
    rw [into,max_eq_right (by linarith)]
    have h1 : p*q/(p+q) < p := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    have h2 : jointLoss x z p q < p*(v-x)^2+q*(0:ℝ)^2 := by
      unfold jointLoss
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
      exact (mul_lt_mul_of_pos_right h1 (by exact sq_pos_of_pos (sub_pos.mpr hx))).trans_le
        (mul_le_mul_of_nonneg_left (by nlinarith) hp.le)
    exact ⟨h2.le,fun h => False.elim (h2.not_ge h)⟩
  rw [out,max_eq_right (by linarith),into,max_eq_left (by linarith)]
  have h1 : p*q/(p+q) < q := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have h2 : jointLoss x z p q < p*(0:ℝ)^2+q*(z-v)^2 := by
    unfold jointLoss
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    exact (mul_lt_mul_of_pos_right h1 (sq_pos_of_pos (sub_pos.mpr hx))).trans_le
      (mul_le_mul_of_nonneg_left (by nlinarith) hq.le)
  exact ⟨h2.le,fun h => False.elim (h2.not_ge h)⟩

def loss (μ : Measure ℝ) (s y x z : ℝ) :=
  jointLoss x z (W μ s y x) (W μ s y z)

lemma loss_nonneg (μ : Measure ℝ) (s y x z : ℝ) : 0 ≤ loss μ s y x z := by
  have hx := W_nonneg μ s y x
  have hz := W_nonneg μ s y z
  unfold loss jointLoss
  positivity

def pair (s y : ℝ) (e : Edge μ d) := loss μ s y (Edge.L e) (Edge.R e)
def shortRisk (μ : Measure ℝ) (d s y : ℝ) := ∑' e : Edge μ d, pair s y e
def shortMM (μ : Measure ℝ) (d s : ℝ) := ∫ y, shortRisk μ d s y


end MMSE
