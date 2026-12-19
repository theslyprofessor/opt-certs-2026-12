/- Derived from HeavyRead.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenQuote
import LowTry1760LightPeak
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5400000
set_option maxRecDepth 64000

def oneGrid : List Rat := [8,9,10,11,12,13,14,15,16,17,18,19]

theorem oneRange {i : Rat} (m : i ∈ oneGrid) : 0 < i/20 ∧ i/20 < 1 := by
  simp only [oneGrid,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def oneRead (v : Row) (e eta K U x A C W Q D z E pay y extra : Rat) (present : Bool) :=
  let land := min (v.a*Q) ((load v e 1 v.p1).cap*A)
  let direct := if present then (C-W)/E+W/min y E else C/E
  decide (direct+extra < pay) ||
  (decide (z=v.s) && oneGrid.any (fun i =>
    let t := i/20
    let w := t*E
    let j := if present then min 1 (w/y) else (0:Rat)
    let fixup := if present then W*max 0 (1/y-1/w) else (0:Rat)
    let bound := fun (u r : Rat) =>
      decide (0 < r ∧ soloTier U e eta x K Q land v.a t u r j/w+fixup+extra < pay)
    let h := 1-z-e
    let rh := E/h
    decide (t*(E-z+pay) ≥ pay) &&
      (bound t (t*(2-t)) || (decide (E ≤ h ∧ w*(h-D) ≥ pay*h) &&
         bound (t*rh) (1-sq (1-t*rh)-sq (1-rh))))))

structure OneReadout (v : Row) (e eta K U x A C W Q D z E pay y extra : Rat)
    (present : Bool) : Prop where
  quote : OneQuote U e eta x K Q (min (v.a*Q) ((load v e 1 v.p1).cap*A))
    v.a C W (1-z-e) E (E-z+pay) D pay y extra present
  direct : E=z → (if present then (C-W)/E+W/min y E else C/E)+extra < pay

def highFloor (v : Row) := 1-v.a-v.l
def highCorner (v : Row) (e hi : Rat) :=
  peakT v e + (highFloor v-v.w)/peakSlope v e hi
def highWidth (v : Row) (e hi z : Rat) :=
  max v.w (highFloor v-peakSlope v e hi*max 0 (z-peakT v e))

structure HeavyFacts (v : Row) (e eta K U x A C W Q B D hi z E pay : Rat) : Prop where
  slope : 0 < peakSlope v e hi
  thin : peakSlope v e hi < 1
  clip : 0 < clipN v e
  tau : 0 < peakT v e
  corner : B/2 ≤ highCorner v e hi
  width : 0 < highWidth v e hi z
  high : highWidth v e hi z ≤ highFloor v
  floor : v.w ≤ highFloor v
  pd : 0 < D
  positive : 0 < pay
  order : z ≤ E
  sparse : OneReadout v e eta K U x A C W Q D z E pay (highFloor v)
    (remnant v e 1 v.p1 z) false
  full : OneReadout v e eta K U x A C W Q D z E pay (highFloor v)
    (remnant v e 1 v.p1 z) true
  endpt : OneReadout v e eta K U x A C W Q D z E pay (highWidth v e hi z)
    (remnant v e 1 v.p1 (max 0 (z-highCorner v e hi))) true

variable {v : Row} {e eta K U x A C W Q B D hi z E pay y extra : Rat} {present : Bool}

theorem oneReadSound (pos : 0 < pay)
    (h : oneRead v e eta K U x A C W Q D z E pay y extra present = true) :
    OneReadout v e eta K U x A C W Q D z E pay y extra present := by
  simp only [oneRead,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  rcases h with direct|⟨_,i,mem,ok,cases⟩
  · exact ⟨Or.inl direct,fun _ => direct⟩
  have t := oneRange mem
  refine ⟨Or.inr ⟨i/20,t.1,Rat.le_of_lt t.2,ok,cases⟩,?_⟩
  intro eq
  have h' := (Rat.mul_lt_mul_right pos).mpr t.2
  rw [eq,show z-z+pay=pay by grind] at ok
  grind

theorem heavyRead
    (h : Private617.heavy v e eta K U x A C W Q B D hi z E pay = true) :
    HeavyFacts v e eta K U x A C W Q B D hi z E pay := by
  simp only [Private617.heavy,Bool.and_eq_true] at h
  obtain ⟨⟨⟨check,sp⟩,fu⟩,ep⟩ := h
  obtain ⟨s,t,n,p,q,l,f,d,r,m⟩ := of_decide_eq_true check
  have fl : v.w ≤ highFloor v := Rat.le_trans (maxBoth _ _).1 f
  exact ⟨s,t,n,p,q,l,f,fl,d,r,m,oneReadSound r sp,oneReadSound r fu,oneReadSound r ep⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.heavyRead
