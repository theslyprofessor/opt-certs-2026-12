/- Derived from OneShare.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ShortestShare

/-! The singleton cases have different list floors. The heavy case
    retains the credit deduction, whereas an assigned vertex can charge
    heavy arrivals separately. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5700000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W O S : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r i prev : Nat} {B u z hi : Rat} {k : V → Int} {x j : V}

omit [Space V] in
theorem singleSafe (G : Graph V) (P : V → Prop) (x j : V) :
    safeList G (fun y => y=x) (sole G P) j = misses G (sole G P j) x := by
  funext t
  apply propext
  constructor
  · exact fun h => ⟨h.1,fun e => h.2 x rfl (G.sym e)⟩
  rintro ⟨a,h⟩
  exact ⟨a,by rintro y rfl u; exact h (G.sym u)⟩

theorem Pressure.heavyShare (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (wx : W x)
    (sub : ∀ b, O b → P b) (lit : ∀ b, S b → L b)
    (hits : ∀ b, S b → G.adj x b) (dis : ∀ b, O b → S b → False)
    (limit : collected P F x ≤ z) (up : z ≤ hi) :
    let X := fun y => y=x
    ∃ w, 0 ≤ w ∧ w ≤ z ∧ rows O (fun b => rows X (F b)) ≤ z-w ∧
      ∀ b, S b → max v.w (1-v.a-v.l-paidPeak v (1/1760) hi w) ≤
        (size (safeList G X (sole G P) b):Rat)*(r:Rat)⁻¹ := by
  intro X
  have out (b y : V) (sb : S b) (xy : X y) : ¬lightPart G P A b y := by
    change y=x at xy
    subst y
    exact fun p => (a.removed.toRemoved.exactW x).mp wx ⟨b,lit b sb,p⟩
  have tot : rows X (collected P F) ≤ z := by rw [weightedOne]; exact limit
  obtain ⟨w,p,q,d,f⟩ := a.shortestShare hr sub lit dis out tot up
  refine ⟨w,p,q,d,?_⟩
  intro b sb
  have bound := f b sb
  rw [show size X=1 from sing x,Rat.intCast_ofNat,Rat.one_mul] at bound
  have lo : v.w ≤ (size (safeList G X (sole G P) b):Rat)*(r:Rat)⁻¹ := by
    have rp := Rat.natCast_pos.mpr (show 0 < r by omega)
    have unit : (r:Rat)*(r:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
    have wide := a.removed.toRemoved.wide b x (lit b sb) wx (hits b sb)
    have mul := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt wide)
      (Rat.le_of_lt (Rat.inv_pos.mpr rp))
    rw [Rat.mul_assoc,unit,Rat.mul_one] at mul
    rw [singleSafe]
    exact mul
  rw [Rat.max_def]
  split <;> assumption

theorem Pressure.assignedShare (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int))
    (lj : L j) (mem : lightPart G P A j x)
    (own : z=missed G (lightPart G P A j) (r:Rat)⁻¹ x) (far : v.s ≤ z) :
    z ≤ v.V+v.a*factorL v ∧
    ∀ b, L b → G.adj x b →
      z-v.a*factorL v ≤ (size (safeList G (fun y => y=x) (sole G P) b):Rat)*(r:Rat)⁻¹ := by
  have rp := Rat.natCast_pos.mpr (show 0 < r by omega)
  have unit : (r:Rat)*(r:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
  have g : LightGuard v (1/1760) := by
    simpa only [Rat.natCast_ofNat] using lightGuard a.stop.row
  have bound : v.w*(r:Rat)*(r:Rat)⁻¹+v.a*factorL v < v.s := by
    rw [Rat.mul_assoc,unit,Rat.mul_one]
    exact g.safe
  obtain ⟨_,uniq,low,high⟩ := assignedSingle frame a.removed lj mem
    (Rat.le_of_lt (Rat.inv_pos.mpr rp)) (Rat.le_of_lt (Rat.mul_pos g.pw rp))
    (a.added j lj) bound (by rw [←own]; exact far)
  rw [Rat.mul_assoc v.V,unit,Rat.mul_one] at high
  refine ⟨by rw [own]; exact high,?_⟩
  intro b lb edge
  rw [uniq b lb edge,singleSafe,own]
  exact low

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.heavyShare
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.assignedShare
