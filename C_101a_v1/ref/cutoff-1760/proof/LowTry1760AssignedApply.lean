/- Derived from AssignedApply.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedService
import LowTry1760AssignedScale
import LowTry1760SlotAssignedOffers
import LowTry1760ResidualGuards

/-! Settle the assigned singleton branch against the actual serving
    function. No minimizer of a relaxed numerical objective enters. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 12000000
set_option maxRecDepth 76000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {n i prev : Nat} {B u z : Rat} {k : V → Int} {x j : V}

/-- An assigned point with deficient credit cannot require extension. -/
theorem Pressure.assignedWith (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (nv : num V = (n:Int)*n+1)
    (frame : Frame G P (n:Int)) (tg : Tangents G (n:Int))
    (bound : cap G (allV V) (n:Int))
    (need : Needed G P L (fun t => t=x) P (n:Int))
    (lj : L j) (mem : lightPart G P A j x)
    (own : z=missed G (lightPart G P A j) (n:Rat)⁻¹ x)
    (low : v.s ≤ z) (bad : collected P F x < z)
    (tests : let K : Rat := ((v.n+i:Nat):Int)
             assignedTests v B u K v.s ∧ assignedTests v B u K (v.V+v.a*factorL v)) : False := by
  let K := ((v.n+i:Nat):Int)
  let X := fun y => y=x
  let O := resting G L P X
  let w := heavySpent P L F x
  obtain ⟨skip,N,m,d,f,α,plan⟩ := a.planSingle hr nv frame tg need
  obtain ⟨base,joint⟩ := a.assignedEstimate hr frame lj mem plan.run.served
  obtain ⟨high,lit⟩ := a.assignedShare hr frame lj mem own low
  obtain ⟨nw,wz,lim⟩ := a.assignedSpend (O:=O) (fun _ t => t.1) bad
  obtain ⟨left,right⟩ := tests
  have g : LightGuard v (1/1760) := lightGuard a.stop.row
  have top : 2*v.l < v.V :=
    (regularOfRow (j:=1) (p:=v.p1) a.stop.row (Or.inl ⟨rfl,rfl⟩)).1
  have pu : 0 ≤ Replacement.budget v B u K := Rat.le_trans (qNonneg a.balance.debit) a.balance.cap
  have pn := (a.roomPos hr frame).2.1
  have le := (remaining a.stop.checked).2.2.1
  obtain ⟨pd,de,py⟩ := assignedScale left right g pu pn le low high wz
  obtain ⟨b,tb,pa,ac,short,other⟩ := assignedPick plan.count pd de base joint
  have light (t : V) (st : specials G L P X t) : assignedWidth v z ≤
      (size (safeList G X (sole G P) t):Rat)*(n:Rat)⁻¹ := by
    obtain ⟨lt,_,y,h,e⟩ := st
    change y=x at h
    subst y
    exact lit t lt e
  apply plan.settle a hr frame bound need lim pa py short light
  intro o
  apply plan.assignedOffers o tb pa ac py short other
  intro s sc
  have pass : AssignedPass s (baseMass v B u K-v.s) (assignedSize v B u K w)
      (assignedWidth v z) (assignedExtra v z w) :=
    assignedPosting sc left right g top (bothCaps a.stop.checked).1 pu pn le low high nw wz
  exact pass.minimum (base b tb)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.assignedWith
