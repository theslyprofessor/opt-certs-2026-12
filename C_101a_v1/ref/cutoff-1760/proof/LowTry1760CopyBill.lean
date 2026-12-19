/- Derived from CopyBill.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignEnergy
import LowTry1760EnergyBudget
import LowTry1760MinimumParts
import RatRows
import LowTry1760CapBasics

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (rows qCast qAdd qConst qMul qMono canR)
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

/-- Linear price calculation. The squared mass is charged in proportion
to excess support, leaving both unused allowance and all of vol(Z).
The volume is credited once in each of the two different inequalities. -/
private theorem priceJoin {A L b Q O T E D X S Z : Rat}
    (p : 0 < A) (pl : 0 ≤ L) (pq : 0 ≤ Q) (limit : O ≤ A)
    (potential : Q + S + T ≤ E) (assigned : D ≤ 2*X+Z*Z-T)
    (lines : A*(2*X+Z*A) ≤ 2*b*A*O + 2*L*(Q*O+A*S)) :
    D + Z*(A-Z) + (1+2*L)*T ≤ 2*b*O + 2*L*E := by
  have q := Rat.mul_le_mul_of_nonneg_left limit (Rat.mul_nonneg pl pq)
  have h := Rat.mul_le_mul_of_nonneg_left potential (Rat.mul_nonneg pl (Rat.le_of_lt p))
  have t := Rat.mul_le_mul_of_nonneg_left assigned (Rat.le_of_lt p)
  apply canR p
  grind

variable {V : Type} [Space V] {G : Graph V} {W P : V → Prop} {f : V → V}

/-- The assignment and all line estimates use the same minimizing
choice. In particular the multiplier may vary without switching
partitions. The parameters A and b are in raw copy counts. -/
theorem copyBill (h : Best G W P) (c : Chooses G W P f)
    (r : Int) {A L b : Rat} (p : 0 < A) (pl : 0 ≤ L)
    (limit : (over G W P:Rat) ≤ A)
    (lines : ∀ y, multi G W P y →
      A*(2*(minWidth G W P y (f y):Rat)+A) ≤
        2*b*A*((deg G P y-1:Int):Rat) +
        2*L*((squares G W P r:Rat)*((deg G P y-1:Int):Rat) +
        A*((2*supportSize G W P y - 2*r - supportLoss G W P y:Int):Rat))) :
    let Z := multi G W P
    let D := debtIn G P (blockAt G W P f)
    let E := vol G W + size P*r*r - 2*r*size W
    (D:Rat) + (size Z:Rat)*(A-(size Z:Rat)) + (1+2*L)*(vol G Z:Rat) ≤
      2*b*(over G W P:Rat) + 2*L*(E:Rat) := by
  intro Z D E
  let x := fun y => minWidth G W P y (f y)
  let e := fun y => deg G P y-1
  let s := fun y => 2*supportSize G W P y - 2*r - supportLoss G W P y
  have a : D ≤ 2*onS Z x+size Z*size Z-vol G Z := assignmentCost h c
  have d : squares G W P r + onS Z s + vol G Z ≤ E := pivotEnergy h r
  have ac := Rat.intCast_le_intCast.mpr a
  have dc := Rat.intCast_le_intCast.mpr d
  rw [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_mul] at ac
  rw [Rat.intCast_add,Rat.intCast_add] at dc
  apply priceJoin p pl (Rat.intCast_nonneg.mpr (squaresNN G W P r)) limit dc ac
  have cost : rows Z (fun y => A*(2*(x y:Rat)+A)) ≤
      rows Z (fun y => 2*b*A*(e y:Rat)+
        2*L*((squares G W P r:Rat)*(e y:Rat)+A*(s y:Rat))) := qMono lines
  rw [qMul,qAdd,qMul,qConst,qAdd,qMul,qMul,qAdd,qMul,qMul,qCast,qCast,qCast] at cost
  have u : over G W P = onS Z e := overMulti h
  rw [u]
  exact cost

/-- No division when the upper allowance vanishes. -/
theorem noExtraDebt (h : Best G W P) (c : Chooses G W P f)
    (no : over G W P ≤ 0) : debtIn G P (blockAt G W P f) ≤ 0 := by
  let Z := multi G W P
  have pe : onS Z (fun _ => 1) ≤ over G W P := by
    rw [overMulti h]
    exact onMono (fun _ py => by have := py.2; omega)
  rw [onConst,Int.mul_one] at pe
  have nz : size Z = 0 := by have := sz Z; omega
  have none (y : V) (p : Z y) : False := by
    have := apartOne Z y p
    have := sz (fun j => Z j ∧ j≠y)
    omega
  have clean (g : V → Int) : onS Z g = 0 := by
    rw [onEq (g:=fun _ => 0) (fun i p => False.elim (none i p)),onConst,Int.mul_zero]
  have a := assignmentCost h c
  change debtIn G P (blockAt G W P f) ≤
    2*onS Z (fun y => minWidth G W P y (f y))+size Z*size Z-onS Z (deg G Z) at a
  rw [clean,clean,nz] at a
  omega

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.copyBill
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.noExtraDebt
