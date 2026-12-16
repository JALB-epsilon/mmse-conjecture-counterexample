import ASeven

/-! # Exact arithmetic for a contact with matching nearest spacings -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE


namespace Three

namespace Sharp


abbrev Nine := Fin 9 → ℝ

def trunk {E : Type} (x : Fin 9 → E) : Fin 5 → E := fun i => x ⟨i.val,by omega⟩

def unit9 (i : Fin 9) : ℕ := if i = 1 ∨ i = 3 then D^2 else D
def scale9 (x : Nine) (i : Fin 9) : ℝ := unit9 i * x i

/-- Exact arithmetic data for a scaled polynomial and its first-order bound. -/
structure Entry where
  center : ℤ
  gradient : Fin 9 → ℤ
  mag : ℕ

namespace Entry

instance : Zero Entry := ⟨⟨0,fun _ => 0,0⟩⟩
instance : One Entry := ⟨⟨1,fun _ => 0,1⟩⟩

instance : Add Entry := ⟨fun x y =>
  ⟨x.center+y.center,fun i => x.gradient i + y.gradient i,x.mag+y.mag⟩⟩

instance : Sub Entry := ⟨fun x y =>
  ⟨x.center-y.center,fun i => x.gradient i - y.gradient i,x.mag+y.mag⟩⟩

instance : Mul Entry := ⟨fun x y =>
  ⟨x.center*y.center,fun i => x.center*y.gradient i + y.center*x.gradient i,10*x.mag*y.mag⟩⟩

instance : SMul ℤ Entry := ⟨fun q x =>
  ⟨q*x.center,fun i => q*x.gradient i,q.natAbs*x.mag⟩⟩

end Entry

namespace Certificate

def V : Fin 9 → ℤ :=
  ![
    14760769388598577095443894838178030718435596942779406853787827530137611634408371,
    222882304639533375286783548285059088134742008694236468412215436057840448058726713,
    154235050973865197053393701023151837981694088940018358505918065370520644728156321,
    172760089101598848483657837936202331292532854160306445630755628925321791130727957,
    -126976296894324042057784633254834542001776924194938060355691087047747846812077998,
    -135757736396232546547565818634032766312320463844670822869608921337974216120781385,
    43484023753996877199646793156475336763263676780834303404139418206461402500172493,
    -218887937992086912709265238506927685956652288100658490945247605487958044204263623,
    -39646177841857488962052626716419582881068147475153364671499265943522425583309745]

def U : Fin 9 → Fin 9 → ℤ :=
  ![
    ![146530508,54344169,9981909,502963,857281,1562841,-931977,-1830261,6100746],
    ![-132592806,6616393,5694318,1301004,1525144,2780367,-1658031,-3256120,10853512],
    ![623409160,215679442,42954294,2017562,343996,627111,-373968,-734417,2448006],
    ![-73630714,-38702863,-11587945,-1597969,-2031309,-3703116,2208299,4336763,-14455580],
    ![-96718982,-57206878,-17233885,-2213192,1349617,2460377,-1467210,-2881377,9604393],
    ![197761294,60424633,10733790,325871,1638955,426126,-254114,-499041,1663437],
    ![172600947,54317593,10226482,369416,12987,-2538046,-14118,-27726,92418],
    ![8865557,-6311951,-3889170,-702117,1790966,3264966,-419370,-3823640,12745207],
    ![-16294790,-12418991,-4396477,-658571,164998,300794,-179374,-3352325,1174188]]

def R : ℕ := 10^55

def radius : ℝ := (R:ℝ)⁻¹

def point : Nine := fun i => V i / (D:ℝ)

def coord (i : Fin 9) : Entry :=
  ⟨(if i = 1 ∨ i = 3 then (D:ℤ) else 1) * V i,
    fun j => if i = j then (unit9 i:ℤ) else 0,4 * unit9 i⟩

def Λ : ℕ := 10^7 * weight 6

def approx : Fin 9 → ℤ := ![147,2228,1542,1727,-1269,-1357,434,-2188,-396]

def units : Fin 9 → ℕ :=
  ![weight 3,weight 4,weight 5,weight 6,D^3,D^3,D^3,D^3,D]

def factor (i : Fin 9) : ℕ := weight 6 / units i

section

variable {E : Type} [Zero E] [One E] [Add E] [Sub E] [Mul E] [SMul ℤ E]

def squarePart (a t : E) := t*t-a*t-((D^2:ℕ):ℤ) • (1:E)

def rootPoly (a b c t : E) := (t-c)*squarePart a t-b*t

def pairPart (a b t : E) :=
  b * (((D^2:ℕ):ℤ) • (1:E) + t*t) + squarePart a t * squarePart a t

/-- Sign of the difference of nearest-pair weight products after clearing denominators. -/
def heavier (x : Fin 9 → E) :=
  (x 1*x 1) * (pairPart (x 0) (x 3) (x 7) * pairPart (x 0) (x 3) (x 8)) -
  (x 3*x 3) * (pairPart (x 0) (x 1) (x 5) * pairPart (x 0) (x 1) (x 6))

def equations (x : Fin 9 → E) : Fin 9 → E :=
  ![Table.difference (trunk x) 3,Table.difference (trunk x) 4,
    Table.difference (trunk x) 5,Table.difference (trunk x) 6,
    rootPoly (x 0) (x 1) (x 2) (x 5),rootPoly (x 0) (x 1) (x 2) (x 6),
    rootPoly (x 0) (x 3) (x 4) (x 7),rootPoly (x 0) (x 3) (x 4) (x 8),
    (x 6-x 5)-(x 8-x 7)]

def mix {E : Type} [Add E] [SMul ℤ E] (x : Fin 9 → E) (i : Fin 9) : E :=
  U i 0 • x 0 + U i 1 • x 1 + U i 2 • x 2 + U i 3 • x 3 + U i 4 • x 4 +
    U i 5 • x 5 + U i 6 • x 6 + U i 7 • x 7 + U i 8 • x 8

def correction (x : Fin 9 → E) : Fin 9 → E :=
  mix (fun i => (factor i:ℤ) • equations x i)

end

def deviation (i j : Fin 9) (c : Entry) : ℤ :=
  (if i = j then (Λ:ℤ) else 0) - c.gradient j

def rowSize (i : Fin 9) (c : Entry) : ℕ :=
  (deviation i 0 c).natAbs + (deviation i 1 c).natAbs + (deviation i 2 c).natAbs +
  (deviation i 3 c).natAbs + (deviation i 4 c).natAbs + (deviation i 5 c).natAbs +
  (deviation i 6 c).natAbs + (deviation i 7 c).natAbs + (deviation i 8 c).natAbs

end Certificate

end Sharp

end Three

end MMSE
