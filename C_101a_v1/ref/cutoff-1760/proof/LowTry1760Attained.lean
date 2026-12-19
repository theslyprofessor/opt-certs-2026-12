/- Derived from Attained.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ChoiceLine
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6400000
set_option maxRecDepth 40000

def lines (m peak cap p z z4 : Rat) : List (Rat × Rat) :=
  let g := min peak (2*m)
  let t := 2-2*g+sq g/(2*m)
  let c₁ := 1-5*m/4+sq (max 0 (3*m/2-peak))/(2*m)
  let c := 1-3*m/8+sq (max 0 (m-peak))/(3*m)
  let h := 3/2-9*m/16+sq (max 0 (5*m/4-peak))/(3*m)
  let D := max p (min cap (t-c₁))
  let x := sq p/D
  let y := sq z/max z (h-c)
  [(x+m/2,t-D-x),(y+m/4,c-y),(z+m/4,max (c-z) (h-2*z)),
    (z4+m/6,1-z4-7*m/36),(0,0)]

def peakJ (m peak p : Rat) : Rat :=
  let g := min peak (2*m)
  2-2*g+sq g/(2*m)-2*p

variable {k m peak cap p z z4 L M : Rat}

theorem eachLine (pc : p < cap) (z0 : 0 ≤ z) (l : 0 ≤ L)
    (base : p+m/2-L*peakJ m peak p ≤ M)
    (prices : ∀ v ∈ lines m peak cap p z z4, v.1-L*v.2 ≤ M) :
    0 ≤ M ∧ lineRule m peak cap p z z4 L M := by
  unfold lines at prices
  dsimp only at prices
  simp only [List.forall_mem_cons] at prices
  obtain ⟨a1,a2,a3,a4,a5,_⟩ := prices
  constructor
  · change (0:Rat)-L*0 ≤ M at a5
    rw [Rat.mul_zero] at a5
    grind
  intro x y a J x0 xy xp _ casesP
  unfold lineCase at casesP
  rcases casesP with ⟨rfl,cprod,up,one,two⟩|⟨rfl,cprod,one,two⟩|⟨lo,hi,one⟩
  · exact clippedEnds x0 xp xy cprod l one two up pc a1 base
  · exact freeEnds x0 z0 xy cprod l one two a2 a3
  · change z4+m/6-L*(1-z4-7*m/36) ≤ M at a4
    have := Rat.mul_le_mul_of_nonneg_left one l
    grind

theorem attained (nm : 0 ≤ m) (p0 : 0 ≤ p) (z0 : 0 ≤ z) :
    ∃ L M : Rat, 0 ≤ L ∧ 0 ≤ M ∧ lineRule m peak cap p z z4 L M ∧
      L+k*M ≤ better (k*(p+m/2)) k p m cap peak z z4 := by
  suffices base : lineRule m peak cap p z z4 0 (p+m/2) by
    unfold better
    split
    · rename_i eligible
      let R := lines m peak cap p z z4
      let j := peakJ m peak p
      rcases lowerFold R R (p+m/2) j k (k*(p+m/2)) with easy|⟨L,l,g⟩
      · refine ⟨0,p+m/2,by decide,by grind,base,?_⟩
        rw [Rat.zero_add]
        exact easy
      obtain ⟨line,others⟩ := upperFold R L (p+m/2-L*j)
      have sol := eachLine (peak:=peak) (m:=m) (z4:=z4) (M:=upperLine R (p+m/2) j L)
        eligible.2 z0 l line others
      exact ⟨L,_,l,sol.1,sol.2,g⟩
    · exact ⟨0,p+m/2,by decide,by grind,base,by rw [Rat.zero_add];exact Rat.le_refl⟩
  intro x y a J _ _ hp ha _
  rw [Rat.zero_mul]
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.attained
