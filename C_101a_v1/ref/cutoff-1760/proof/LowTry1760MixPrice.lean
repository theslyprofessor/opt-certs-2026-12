/- Derived from MixPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BinaryPrice
import Corners
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000
variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {r k : Int}

def adjPart (G : Graph V) (P L W : V → Prop) (w : V → Rat) :=
  rows L (fun i => w i * (gRow G P W i : Rat))

def pairPart (G : Graph V) (P L : V → Prop) (w : V → Rat) :=
  rows L (fun i => rows L (fun j => w i*w j*(I (i≠j):Rat)*(eRow G P i j:Rat)))

def deficit (G : Graph V) (P L : V → Prop) (r : Int) (w : V → Rat) :=
  rows L (fun i => w i * (bDef G P r i : Rat))

theorem qSquare (x : Rat) : 0 ≤ x*x := by
  by_cases p : 0 ≤ x
  · exact Rat.mul_nonneg p p
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem linearPrice (G : Graph V) (P L W : V → Prop) (r k : Int) (w : V → Rat) :
    rows L (fun i => w i * (unary G P W r k i : Rat)) =
      2*adjPart G P L W w + 2*((size W-k*r:Int):Rat)*deficit G P L r w -
        2*(r:Rat)*(k:Rat)*rows L w := by
  unfold adjPart deficit
  rw [←qMul,←qMul,←qMul,←qAdd,←qSub]
  apply qEq
  intro i _
  simp only [unary,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_add]
  grind

theorem qSquareRows (L : V → Prop) (f : V → Rat) :
    rows L f*rows L f = rows L (fun i => rows L (fun j => f i*f j)) := by
  simp only [qMul,qRight]

theorem pairPrice (G : Graph V) (P L : V → Prop) {r : Int} (hr : 0 ≤ r) (w : V → Rat) :
    pairPart G P L w - deficit G P L r w * deficit G P L r w -
      rows L w * rows L w * (r:Rat) ≤
    rows L (fun i => rows L (fun j => w i * w j * (off (binary G P r) i j:Rat))) := by
  unfold pairPart deficit
  rw [qSquareRows,qSquareRows,←qRight,←qSub,←qSub]
  apply qMono
  intro i li
  rw [←qRight,←qSub,←qSub]
  apply qMono
  intro j lj
  by_cases h : i=j
  · subst j
    have p := qSquare (w i * (bDef G P r i:Rat))
    have q := Rat.mul_nonneg (qSquare (w i)) (Rat.intCast_nonneg.mpr hr)
    rw [off,if_pos rfl,neg (show ¬i≠i from fun e => e rfl)]
    simp only [Rat.intCast_ofNat,Rat.mul_zero,Rat.zero_mul]
    grind
  · rw [off,if_neg h,pos h]
    simp only [binary,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat]
    grind

/-- Fractional weighted union. All quantities except w are still in raw point
units, and the nonnegative correction on each diagonal was discarded only
after interpolation. -/
theorem mixed (frame : Frame G P r) (tangent : Tangents G r)
    (heavy : HasHeavy G P L W) (subL : ∀ i, L i → P i)
    (hk : 2 ≤ k) (enough : k+size L ≤ r)
    (w : V → Rat) (bounds : ∀ i, L i → 0 ≤ w i ∧ w i ≤ 1) :
    let d := ((size W-k*r:Int):Rat)
    let b := deficit G P L r w
    let m := rows L w
    2*adjPart G P L W w + pairPart G P L w ≤ (beta G W r k:Rat) +
      (d-b)*(d-b) + (r:Rat)*(((k:Rat)+m)*((k:Rat)+m)-(k:Rat)) := by
  have base := weighted (f:=unary G P W r k) (g:=off (binary G P r))
    (s:=start G W r k) (fun i => by simp [off])
    (fun _ s => binaryPrice frame tangent heavy subL hk enough s) w bounds
  have q := pairPrice G P L (r:=r) (by have := sz L; omega) w
  rw [multi,linearPrice,start] at base
  simp only [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at base ⊢
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.mixed
