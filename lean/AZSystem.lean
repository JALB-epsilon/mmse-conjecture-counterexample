import AZExpansion
import AZSigns

/-! # Smooth division for six variable observation times -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp

open Design
open scoped ContDiff

abbrev Input := ℝ × Six × Coords

variable {z₀ : Params} (A : Chart first z₀) (B : Chart Design.second z₀)

def region : Set (Six × Coords) := allowed ×ˢ (reduce ⁻¹' domain A B)

lemma region_open : IsOpen (region A B) :=
  allowed_open.prod ((domain_open A B).preimage reduce_smooth.continuous)

def testAt (i : Fin 6) (v : Input) :=
  sample A B (v.2.1 i) (v.1,reduce v.2.2)

lemma test_smooth (i : Fin 6) :
    ContDiffOn ℝ ∞ (testAt A B i) (cylinder (region A B)) := by
  let V := cylinder (region A B)
  have ho : IsOpen V := isOpen_univ.prod (region_open A B)
  have hs : ContDiffOn ℝ ∞ (fun v : Input => v.2.1 i) V := by fun_prop
  have hp : ∀ v ∈ V, 0 < v.2.1 i := fun _ h => h.2.1.1 i
  have hr : ContDiffOn ℝ ∞ (fun v : Input => reduce v.2.2) V :=
    reduce_smooth.comp_contDiffOn (by fun_prop)
  refine ContDiffOn.mul
    (f:=fun v : Input => 1 + ((reduce v.2.2).1^2+1)*(v.2.1 i*v.1^2))
    (by unfold reduce; fun_prop) (ContDiffOn.sub ?_ ?_)
  · exact response_on A ho hr (fun _ hw => hw.2.2.1.1)
      (r:=fun v => v.1*(reduce v.2.2).1) (by unfold reduce; fun_prop) hs hp
  exact response_on B ho hr (fun _ hw => hw.2.2.1.2) contDiffOn_fst hs hp

def linearTest (j : Fin 6) (v : Input) :=
  ∑ i, row j v.2.1 i * testAt A B i v

lemma linear_smooth (j : Fin 6) :
    ContDiffOn ℝ ∞ (linearTest A B j) (cylinder (region A B)) :=
  ContDiffOn.sum fun i _ =>
    ((row_smooth j i).comp (f:=fun v : Input => v.2.1)
      (by fun_prop) (fun _ hv => hv.2.1)).mul (test_smooth A B i)

lemma linear_asymptotic (j : Fin 6) (w : Six × Coords) (hw : w ∈ region A B) :
    Tendsto (fun a : ℝ => linearTest A B j (a,w) / a^(2*degree j+2))
      (𝓝[>] 0) (𝓝 (coeff (reduce w.2) (degree j))) := by
  obtain ⟨_,hf,h⟩ := sample_expansion A B (show reduce w.2 ∈ domain A B from hw.2)
  refine ((project hf hw.1 (coeff_one _) j).comp down_sq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  simp only [linearTest,testAt,h _ _ ha',mul_left_comm (row j w.1 _) (a^2),← Finset.mul_sum,
    Function.comp_apply,pow_add,pow_mul]
  field_simp
  simp only [mul_comm (a^2)]

structure Scaled where
  G : Fin 6 → Input → ℝ
  smooth : ∀ j, ContDiffOn ℝ ∞ (G j) (cylinder (region A B))
  initial : ∀ j w, w ∈ region A B → G j (0,w) = coeff (reduce w.2) (degree j)
  recover : ∀ {a : ℝ} {t z}, 0 < a → (t,z) ∈ region A B → (∀ j, G j (a,t,z) = 0) →
    ∀ i, discrepancy A B z (a^2*t i) = 0

lemma scaled_system : Nonempty (Scaled A B) := by
  choose G hs h₀ he using fun j => smooth_divide (region_open A B) (linear_smooth A B j)
    _ _ (linear_asymptotic A B j)
  refine ⟨⟨G,hs,h₀,?_⟩⟩
  intro a t z ha hz h i
  have hrow (j : Fin 6) : linearTest A B j (a,t,z) = 0 := by
    have hh := h j
    rw [he j _ hz a ha.ne'] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (pow_ne_zero _ ha.ne')
  have hx := separate hz.1 (fun k => testAt A B k (a,t,z)) hrow i
  simp only [testAt,sample] at hx
  have hpos : 0 < 1 + ((reduce z).1^2 + 1)*(t i*a^2) := by
    have : 0 < t i := hz.1.1 i
    positivity
  have hv := (mul_eq_zero.mp hx).resolve_left hpos.ne'
  have hB := B.dilate (reduce z) ha 1 (t i)
  rw [mul_one] at hB
  rw [A.dilate _ ha,hB,← mul_sub] at hv
  exact (mul_eq_zero.mp hv).resolve_left (pow_pos ha _).ne'


end Sharp

end Three

end MMSE
