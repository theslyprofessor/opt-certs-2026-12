/- Derived from LineGraph.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BandLine
import LowTry1760CopyLists
import LowTry1760KeepActual
import LowTry1760AssignEnergy

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (pull subunion Tangents rows deficit)
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]

structure LineGraph (G : Graph V) (P L W : V → Prop) (r : Int) (w : V → Rat)
    (F : Graph (V × U)) (A : V × U → Prop)
    (ρ R b peak D e n cap : Rat) : Prop where
  best : Best F (fun z => W z.1) A
  space : size A + size L ≤ r
  price : subunion G P L W r w F
  tangent : Tangents G r
  copies : 0 < num U
  monoF : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y
  caps : ∀ i, L i → 1*w i ≤ 1
  pos : 0 < ρ
  mass : (num U:Rat)*ρ=R
  unit : (r:Rat)*R=1
  eps : 0 ≤ R ∧ R ≤ e
  cost : ((vol F (fun z => W z.1)-vol (pull G (@Prod.fst V U)) (fun z => W z.1):Int):Rat)*ρ*ρ ≤ 2*b
  land : 0 ≤ deficit G P L r w*R ∧ deficit G P L r w*R ≤ D
  count : 0 ≤ rows L w ∧ rows L w ≤ n
  gaps : ∀ S : V × U → Prop, (∀ i, S i → A i) →
    let d := ((size S*(r*num U) - size (homes F (fun z => W z.1) A S):Int):Rat)*ρ
    (-peak) ≤ d ∧ d ≤ peak ∧ -(cap-1) ≤ d

def perPoint (F : Graph (V × U)) (X A : V × U → Prop) (f : V × U → V × U)
    (r : Int) (ρ m L M : Rat) : Prop :=
  let B := m/ρ
  ∀ y, multi F X A y →
    B*(2*(minWidth F X A y (f y):Rat)+B) ≤
      2*(M/ρ)*B*((deg F A y-1:Int):Rat) +
      2*L*((squares F X A (r*num U):Rat)*((deg F A y-1:Int):Rat) +
      B*((2*supportSize F X A y - 2*(r*num U) - supportLoss F X A y:Int):Rat))

end FixGraph.Front.Inversion
