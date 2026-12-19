/- Derived from PrefixW.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760StopW

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {i x : V}

def demand (G : Graph V) (W : V → Prop) (i y : V) := W y ∧ G.adj y i

def rowDef (G : Graph V) (P : V → Prop) (r : Nat) (i : V) :=
  (((r:Int)-size (sole G P i):Int):Rat)/(r:Rat)

def rowDemand (G : Graph V) (W : V → Prop) (r : Nat) (i : V) :=
  (size (demand G W i):Rat)/(r:Rat)

/-- All units are normalized masses. -/
structure PrefixData (v : Row) (e h m z a : Rat) : Prop where
  nn : 0 ≤ h
  top : h ≤ m
  bound : m ≤ v.m
  wide : v.w ≤ z
  lo : 0 ≤ a
  cap : a ≤ v.a
  short : z ≤ v.V → ∀ p : Rat, 0 < 1-z-p →
    v.a < 2*(p-e)*(1-z-p) → (h+a)*(1-z-p) ≤ a
  long : v.V < z → h*(1-e/2-h/2-z) ≤ a

theorem demandBound {r : Int} {R prev j : Nat} {u tail : Rat} {v : Row}
    (h : Frame G P r) (st : Stop G P r R prev tail v j u L)
    (heavy : HasHeavy G P L W) (li : L i) :
    (size (demand G W i):Rat) ≤ v.m*(r:Rat) := by
  have sub : size (demand G W i) ≤ size (newly G P L i) := by
    apply sizeMono
    intro y t
    exact lightDemands h st.sub heavy li t.1 t.2
  exact Rat.le_trans (Rat.intCast_le_intCast.mpr sub) (st.stopped i li)

private theorem cancelPos {x y t : Rat} (ht : 0 < t) (b : x*t ≤ y*t) : x ≤ y := by
  apply Classical.byContradiction
  intro no
  have := (Rat.mul_lt_mul_right (c:=t) ht).mpr (show y < x by grind)
  grind

private theorem normalizedLong {r e D H Z d h z : Rat}
    (rp : 0 < r) (er : 1 ≤ e*r) (nnD : 0 ≤ D) (nnH : 0 ≤ H)
    (du : d*r=D) (hu : h*r=H) (zu : z*r=Z)
    (raw : 2*(r-1)*(H-D) ≤ 2*Z*H+H*H-H) :
    h*(1-e/2-h/2-z) ≤ d := by
  have q := Rat.mul_le_mul_of_nonneg_right er nnH
  have key : H*(2*r-e*r-H-2*Z) ≤ 2*D*r := by grind
  have b : (h*r)*(2*r-e*r-h*r-2*(z*r)) ≤ 2*(d*r)*r := by
    rw [hu,zu,du]
    exact key
  apply cancelPos rp
  apply cancelPos rp
  grind

/-- Fractional normalization of the actual initial-segment bounds.
Ties are all counted. The long-list inequality uses h itself. -/
theorem prefixData {r R prev j : Nat} {u tail : Rat} {v : Row}
    {A : V → V → Prop} {k : V → Int}
    (hr : R ≤ r) (frame : Frame G P (r:Int))
    (st : Stop G P (r:Int) R prev tail v j u L)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (t : Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)))
    (slots : ∀ i, L i → Places ((r:Int)-size (sole G P i)) (k i) (1-v.w-v.p0))
    (li : L i) (wx : W x) (e : G.adj x i) :
    PrefixData v (1/(R:Rat)) ((size (through G P W i x):Rat)/(r:Rat))
      (rowDemand G W r i) ((width G P i x:Rat)/(r:Rat)) (rowDef G P r i) := by
  let F := through G P W i x
  let D := (r:Int)-size (sole G P i)
  let H := size F
  let Z := width G P i x
  let d := rowDef G P r i
  let m := rowDemand G W r i
  let h := (H:Rat)/(r:Rat)
  let z := (Z:Rat)/(r:Rat)
  let eps := 1/(R:Rat)
  have rp : 0 < R := by have := st.limit; omega
  have nr := Rat.natCast_pos.mpr rp
  have ru : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have rn : (r:Rat) ≠ 0 := by grind
  have er : 1 ≤ eps*(r:Rat) := by
    have f : 0 ≤ eps := by
      unfold eps; rw [Rat.div_def,Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr nr)
    have g := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hr) f
    unfold eps at g
    rw [Rat.div_mul_cancel (show (R:Rat) ≠ 0 by grind)] at g
    exact g
  have du : d*(r:Rat) = (D:Rat) := Rat.div_mul_cancel rn
  have mu : m*(r:Rat) = (size (demand G W i):Rat) := Rat.div_mul_cancel rn
  have hu : h*(r:Rat) = (H:Rat) := Rat.div_mul_cancel rn
  have zu : z*(r:Rat) = (Z:Rat) := Rat.div_mul_cancel rn
  have nd : 0 ≤ (D:Rat) := Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr (frame.limit i (st.sub i li)))
  have nh : 0 ≤ (H:Rat) := Rat.intCast_nonneg.mpr (sz _)
  change PrefixData v eps h m z d
  refine ⟨?_,?_,?_,?_,?_,cb i li,?_,?_⟩
  · apply cancelPos ru
    rw [Rat.zero_mul,hu]
    exact nh
  · apply cancelPos ru
    rw [mu,hu]
    exact Rat.intCast_le_intCast.mpr (sizeMono (P:=F) (fun y p => ⟨p.1,p.2.1⟩))
  · apply cancelPos ru
    rw [mu]
    have b := demandBound frame st t.heavy li
    rw [Rat.intCast_natCast] at b
    exact b
  · apply cancelPos ru
    rw [zu]
    exact Rat.le_of_lt (t.wide i x li wx e)
  · apply cancelPos ru
    rw [Rat.zero_mul,du]
    exact nd
  · intro sm p pos sp
    have short : (width G P i x:Rat) ≤ v.V*(r:Rat) := by
      have g := Rat.mul_le_mul_of_nonneg_right sm (Rat.le_of_lt ru)
      rw [zu] at g
      exact g
    have dx : (D:Rat) ≤ v.a*(r:Rat) := by
      rw [←du]
      exact Rat.mul_le_mul_of_nonneg_right (cb i li) (Rat.le_of_lt ru)
    have ri : 0 < ((r:Int):Rat) := by rw [Rat.intCast_natCast]; exact ru
    have ei : 1 ≤ eps*((r:Int):Rat) := by rw [Rat.intCast_natCast]; exact er
    have ci : (D:Rat) ≤ v.a*((r:Int):Rat) := by rw [Rat.intCast_natCast]; exact dx
    have capZ := closeBound frame (st.sub i li) ri ei ci pos sp
    rw [Rat.intCast_natCast,zu] at capZ
    have upper : 1-v.w-v.p0 ≤ 1 := (rowGuards v st.row).2.2.2.1
    have low := (slots i li).lower upper
    obtain ⟨full,count⟩ := t.prefix frame li wx e short
    have u : H + D ≤ size (closeTo G P i (Z:Rat)) := by
      unfold H D F Z
      omega
    have a := Rat.intCast_le_intCast.mpr u
    rw [Rat.intCast_add] at a
    have g := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt pos)) capZ
    apply cancelPos ru
    rw [Rat.mul_assoc,Rat.mul_comm (1-z-p),←Rat.mul_assoc,Rat.add_mul,hu,du]
    exact g
  · intro _
    have apart (y : V) (s : sole G P i y) (f : F y) : False :=
      notSole (lightDemands frame st.sub t.heavy li f.1 f.2.1).1 i s
    have upper (y : V) (f : F y) : size (misses G (sole G P i) y) ≤ Z := f.2.2
    have q := sharpQuota frame (frame.rows i (st.sub i li)) apart upper (sz F) (Int.le_refl _)
    change 2*((r:Int)-1)*(H-D) ≤ 2*Z*H+H*H-H at q
    have cast := Rat.intCast_le_intCast.mpr q
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,
      Rat.intCast_ofNat,Rat.intCast_natCast] at cast
    exact normalizedLong ru er nd nh du hu zu cast

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.prefixData
