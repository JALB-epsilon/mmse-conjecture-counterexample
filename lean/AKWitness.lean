import AKTransfer

/-! # Exact center and preconditioner for the contraction -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three


/-- A value, first partials and one absolute majorant for the value, gradient and
quadratic error on the prescribed ball. All entries are integers. -/
structure Stamp where
  center : ℤ
  gradient : Fin 5 → ℤ
  mag : ℕ

namespace Stamp

instance : Zero Stamp := ⟨⟨0,fun _ => 0,0⟩⟩
instance : One Stamp := ⟨⟨1,fun _ => 0,1⟩⟩

instance : Add Stamp := ⟨fun x y =>
  ⟨x.center+y.center,fun i => x.gradient i + y.gradient i,x.mag+y.mag⟩⟩

instance : Sub Stamp := ⟨fun x y =>
  ⟨x.center-y.center,fun i => x.gradient i - y.gradient i,x.mag+y.mag⟩⟩

instance : Mul Stamp := ⟨fun x y =>
  ⟨x.center*y.center,fun i => x.center*y.gradient i + y.center*x.gradient i,10*x.mag*y.mag⟩⟩

instance : SMul ℤ Stamp := ⟨fun q x =>
  ⟨q*x.center,fun i => q*x.gradient i,q.natAbs*x.mag⟩⟩

end Stamp

namespace Witness

def V : Fin 5 → ℤ :=
  ![42301222902843052712820211448658480513476627935821709590844835457611080626173007,
    205306376938235090135742022014522420652173353347939347862062019910807326091385510,
    233252745892432952065153378556343354796475842005883087477423402130626683559027725,
    158905753880244637403238020926326720466557062354082446807113847920645896301325818,
    -52839390317736093225622924741967848222930760109275127230730294169804041298723708]

def U : Fin 5 → Fin 5 → ℤ :=
  ![![-30779562,-6632741,-1653329,-179812,-12729],
    ![33207851,8724146,1876499,129427,530],
    ![-79689294,-15577183,-3265336,-239528,-14106],
    ![5941813,2498776,921014,174823,21007],
    ![-154605314,-39104979,-9726286,-1162710,-78845]]

/-- Inverse radius, used to keep all certificate checks integral. -/
def R : ℕ := 10^55

def radius : ℝ := (R:ℝ)⁻¹

def point : Point := fun i => V i / (D:ℝ)

def coord (i : Fin 5) : Stamp :=
  ⟨(if i = 1 ∨ i = 3 then (D:ℤ) else 1) * V i,
    fun j => if i = j then (scaleAt i:ℤ) else 0,4 * scaleAt i⟩

def Λ : ℕ := 10^6 * weight 7

def multiplier (i : Fin 5) : ℕ := weight 7 / weight (i.val+3)

def mix {E : Type} [Add E] [SMul ℤ E] (x : Fin 5 → E) (i : Fin 5) : E :=
  U i 0 • x 0 + U i 1 • x 1 + U i 2 • x 2 + U i 3 • x 3 + U i 4 • x 4

def correction {E : Type} [Zero E] [One E] [Add E] [Sub E] [Mul E] [SMul ℤ E]
    (x : Fin 5 → E) : Fin 5 → E :=
  mix (fun i => (multiplier i:ℤ) • Table.difference x (i.val+3))

def deviation (i j : Fin 5) (c : Stamp) : ℤ :=
  (if i = j then (Λ:ℤ) else 0) - c.gradient j

def rowSize (i : Fin 5) (c : Stamp) : ℕ :=
  (deviation i 0 c).natAbs + (deviation i 1 c).natAbs + (deviation i 2 c).natAbs +
    (deviation i 3 c).natAbs + (deviation i 4 c).natAbs

end Witness


end Three

end MMSE
