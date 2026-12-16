import ADEval
import ADAsymptotic

/-! # A smooth system of seven equations for the prescribed observation times -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Design

open scoped ContDiff

def raw (z : Params) (n : ℕ) :=
  (z.1^2)^(n+1)*(first z).term n - (second z).term n

def coeff (z : Params) := enhance (raw z) (z.1^2 + 1)

lemma coeff_zero (z : Params) : coeff z 0 = z.1^2 - 1 := by
  simp only [coeff,enhance,raw,(first z).first_terms.1,(second z).first_terms.1,zero_add,pow_one,mul_one]

lemma coeff_one (z : Params) : coeff z 1 = 0 := by
  rw [coeff,show 1 = (0:ℕ)+1 from rfl,enhance]
  change raw z 1 + (z.1^2 + 1) * raw z 0 = 0
  simp only [raw,(first z).first_terms.1,(second z).first_terms.1,
    (first z).first_terms.2.1,(second z).first_terms.2.1]
  ring

lemma coeff_two (q : ℝ) (x : Point) :
    coeff (1,q,x) 2 = -(x 0 * q) - q^2/2 := by
  let z : Params := (1,q,x)
  change raw z 2 + (z.1^2 + 1) * raw z 1 = _
  simp only [raw,(first z).first_terms.2.2,(second z).first_terms.2.2,
    (first z).first_terms.2.1,(second z).first_terms.2.1]
  dsimp [z,first,second]
  ring

lemma raw_base (x : Point) (n : ℕ) :
    raw (base x) n = (left x).term n - (right x).term n := by
  simp only [raw,base_first,base_second]
  simp [base]

lemma raw_two (x : Point) : raw (base x) 2 = 0 := by
  rw [raw_base,(left x).first_terms.2.2,(right x).first_terms.2.2]
  simp [left,right]

variable {z₀ : Params} {t : Vec} (A : Chart first z₀) (B : Chart second z₀)

def domain := A.U ∩ B.U ∩ {z | 0 < z.1}

lemma domain_open : IsOpen (domain A B) :=
  (A.openSet.inter B.openSet).inter (isOpen_lt continuous_const continuous_fst)

lemma domain_mem (hz : 0 < z₀.1) : z₀ ∈ domain A B := ⟨⟨A.mem,B.mem⟩,hz⟩

def sample (s : ℝ) (v : ℝ × Params) :=
  (1 + (v.2.1^2 + 1) * (s*v.1^2)) *
    (A.response (v.1*v.2.1) v.2 s - B.response v.1 v.2 s)

lemma sample_smooth {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (sample A B s) (cylinder (domain A B)) := by
  have ho := isOpen_univ.prod (domain_open A B) (X:=ℝ)
  refine ContDiffOn.mul (f:=fun v : ℝ × Params => 1 + (v.2.1^2 + 1) * (s*v.1^2))
    (by fun_prop) (ContDiffOn.sub ?_ ?_)
  · exact A.response_smooth ho (fun _ hv => ⟨hv.1,hv.2.1.1⟩)
      (r:=fun v => v.1*v.2.1) (by fun_prop) hs
  exact B.response_smooth ho (fun _ hv => ⟨hv.1,hv.2.1.2⟩) contDiff_fst hs

lemma sample_expansion {z : Params} (hz : z ∈ domain A B) :
    ∃ f, Expansion f (coeff z) ∧
      ∀ s a : ℝ, 0 < a → sample A B s (a,z) = a^2 * f (s*a^2) := by
  obtain ⟨X,hX⟩ := A.model z hz.1.1
  obtain ⟨Y,hY⟩ := B.model z hz.1.2
  have hr : 0 < z.1 := hz.2
  have h := (((expansion_law X).scale (pow_pos hr 2)).sub
    (expansion_law Y)).enhance (z.1^2+1)
  refine ⟨_,h,fun s a ha => ?_⟩
  simp only [sample,A.scaled X hX (mul_pos ha hr),B.scaled Y hY ha]
  ring_nf

def row (P : Projector t) (j : Fin 7) (v : ℝ × Params) :=
  ∑ i, P.row j i * sample A B (t i) v

lemma row_smooth (ht : ∀ i, 0 < t i) (P : Projector t) (j : Fin 7) :
    ContDiffOn ℝ ∞ (row A B P j) (cylinder (domain A B)) :=
  ContDiffOn.sum fun i _ => contDiffOn_const.mul (sample_smooth A B (ht i))

lemma row_asymptotic (ht : ∀ i, 0 < t i) (P : Projector t) (j : Fin 7)
    (z : Params) (hz : z ∈ domain A B) :
    Tendsto (fun a : ℝ => row A B P j (a,z) / a^(2*degree j+2))
      (𝓝[>] 0) (𝓝 (coeff z (degree j))) := by
  obtain ⟨_,hf,h⟩ := sample_expansion A B hz
  refine ((hf.project ht P (coeff_one z) j).comp down_sq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  simp only [row,h _ _ ha',mul_left_comm (P.row j _) (a^2),← Finset.mul_sum,
    Function.comp_apply,pow_add,pow_mul]
  field_simp
  simp only [mul_comm (a^2)]

structure System (t : Vec) (A : Chart first z₀) (B : Chart second z₀) where
  G : Fin 7 → ℝ × Params → ℝ
  smooth : ∀ j, ContDiffOn ℝ ∞ (G j) (cylinder (domain A B))
  initial : ∀ j z, z ∈ domain A B → G j (0,z) = coeff z (degree j)
  recover : ∀ {a : ℝ} {z}, 0 < a → z ∈ domain A B → (∀ j, G j (a,z) = 0) →
    ∀ i, A.response (a*z.1) z (t i) = B.response a z (t i)

lemma system (ht : ∀ i, 0 < t i) (hi : Function.Injective t) :
    Nonempty (System t A B) := by
  obtain ⟨P⟩ := projector ht hi
  choose G hs h₀ he using fun j => smooth_divide (domain_open A B) (row_smooth A B ht P j)
    _ _ (row_asymptotic A B ht P j)
  refine ⟨⟨G,hs,h₀,?_⟩⟩
  intro a z ha hz h i
  have hrow (j : Fin 7) : row A B P j (a,z) = 0 := by
    have hh := h j
    rw [he j z hz a ha.ne'] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (pow_ne_zero _ ha.ne')
  have hsamp := P.separate (fun k => sample A B (t k) (a,z)) hrow i
  simp only [sample] at hsamp
  have hpos : 0 < 1 + (z.1^2 + 1)*(t i*a^2) := by
    have := ht i
    positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsamp).resolve_left hpos.ne')

end Design

end Three

end MMSE
