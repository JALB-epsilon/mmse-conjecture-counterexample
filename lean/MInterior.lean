import MFirstScale

/-! # Exact formula for the interaction between the endpoints of a block -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r P Q W : ℝ}
  {m n i j k : ℕ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ T C h q p : ℝ} {e f : ℝ × ℝ}


/-- The endpoint cost can be written using only the total mass and
the center of the interior. -/
def interaction (a b u v : ℝ) :=
  (2*a*b+a^2*(u/(1+u))+b^2*(v/(1+v)))/(1+u+v)

lemma interaction_le (a b : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ t) :
    interaction a b u t ≤ (a+b)^2/(1+u+t) := by
  unfold interaction
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : u/(1+u) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h2 : t/(1+t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]

lemma interaction_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ t) :
    |interaction a b u t| ≤ (a+b)^2 := by
  rw [abs_of_nonneg (show 0 ≤ interaction a b u t by unfold interaction; positivity)]
  exact (interaction_le a b hu hv).trans (div_le_self (sq_nonneg _) (by linarith))

lemma interaction_cont (a b : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => interaction a b z.1 z.2) (0,0) := by
  unfold interaction
  fun_prop (disch:=norm_num)

lemma energy_gain (hw : ∀ z ∈ S, 0 < w z) (hp : 0 < w x) (hx : x ∉ S) :
    energy (insert x S) w = energy S w +
      w x*(∑ z ∈ S, w z)/(w x+∑ z ∈ S, w z)*(x-center S w)^2 := by
  have hs := Finset.sum_nonneg (fun z hz => (hw z hz).le)
  have hf : 0 < w x+∑ z ∈ S, w z := by positivity
  have he : center (insert x S) w =
      (w x*x+center S w*(∑ z ∈ S, w z))/(w x+∑ z ∈ S, w z) := by
    rw [center_mul hw,center,Finset.sum_insert hx,Finset.sum_insert hx]
  change atPoint (insert x S) w (center (insert x S) w) = _
  rw [at_insert hx,block_complete hw,he]
  field_simp
  ring

lemma gain_both (h : Inside S w l r) :
    energy (insert l (insert r S)) w = energy S w +
      (w l*(∑ z ∈ S, w z)*(center S w-l)^2+w r*(∑ z ∈ S, w z)*(r-center S w)^2+
        w l*w r*(r-l)^2)/(w l+w r+∑ z ∈ S, w z) := by
  have hx : r ∉ S := fun hm => (h.hr _ hm).false
  have hy : l ∉ insert r S := by simp [h.h.ne,show l ∉ S from fun hm => (h.hl _ hm).false]
  have hf := Finset.sum_nonneg (fun z hz => (h.hw z hz).le)
  have hp := h.hp
  have hq := h.hq
  have he : center (insert r S) w =
      (w r*r+center S w*(∑ z ∈ S, w z))/(w r+∑ z ∈ S, w z) := by
    rw [center_mul h.hw,center,Finset.sum_insert hx,Finset.sum_insert hx]
  rw [energy_gain h.back h.hp hy,energy_gain h.hw h.hq hx,Finset.sum_insert hx,he,
    ←add_assoc (w l) (w r)]
  field_simp
  ring

lemma gain_algebra (ha : 0 < P) (hb : 0 < Q) (hw : 0 < W) (a b : ℝ) :
    (P*W*a^2+Q*W*b^2+P*Q*(a+b)^2)/(P+Q+W) -
      (P*W/(P+W)*a^2+Q*W/(Q+W)*b^2) =
      P*Q/W*interaction a b (P/W) (Q/W) := by
  have h1 : P/W/(1+P/W) = P/(P+W) := by field_simp; ring
  have h2 : Q/W/(1+Q/W) = Q/(Q+W) := by field_simp; ring
  have h3 : 1+P/W+Q/W = (P+Q+W)/W := by field_simp; ring
  rw [interaction,h1,h2,h3,div_div_eq_mul_div]
  field_simp
  ring

lemma Inside.collapse (h : Inside S w l r) (hs : S.Nonempty) :
    diff S w l r = w l*w r/(∑ z ∈ S, w z)*
      interaction (center S w-l) (r-center S w)
        (w l/(∑ z ∈ S, w z)) (w r/(∑ z ∈ S, w z)) := by
  have h1 : l ∉ S := fun hm => (h.hl _ hm).false
  have h2 : r ∉ S := fun hm => (h.hr _ hm).false
  rw [diff,gain_both h,energy_gain h.hw h.hp h1,energy_gain h.hw h.hq h2,
    ←gain_algebra h.hp h.hq (Finset.sum_pos h.hw hs),
    show center S w-l+(r-center S w) = r-l by ring,sub_sq_comm l]
  ring


end MMSE
