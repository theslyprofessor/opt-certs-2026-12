/- Derived from ZeroTerms.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

structure ZeroGuards (v : Row) (e : Rat) : Prop where
  mass : 0 < v.m
  pos : 0 < v.a
  pad : v.p0 ≤ v.p
  testW : v.a < 2*(v.p0-e)*(1-v.w-v.p0)
  testV : v.a < 2*(v.p-e)*(1-v.V-v.p)
  pV : 0 < 1-v.V-v.p
  w : 0 < v.w
  V : v.w < v.V
  below : v.V < 1-(v.m+e)/2
  e0 : 0 ≤ e
  scaled : v.mult*(load v e 0 v.p0).cap < 1

theorem zeroGuards {v : Row} {R prev : Nat} {tail : Rat}
    (row : rowOK v R prev tail = true) : ZeroGuards v (1/(R:Rat)) := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse] at row
  have g := row.1.1.1.1
  have a := row.1.1.1.2
  have b := row.1.1.2
  obtain ⟨_,_,_,_,_,_,_,_,_,nr,_,_,_,_,pa,pm,_,w,l,y,t,_,_,_,_,_,_,
       _,p0,p1,p2,q,_,_,_,_,_,_,_,_,_,scale,_⟩ := g
  clear row
  have nr' : 0 < R := by omega
  have ep : 0 ≤ 1/(R:Rat) := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr nr'))
  exact ⟨pm,pa,by grind,a,b,by grind,w,by grind,t,ep,scale⟩

def tiny0 (v : Row) :=
  v.a * max ((v.w+v.p0)/(v.w*(1-v.w-v.p0))) ((v.V+v.p)/(v.V*(1-v.V-v.p)))

def large0 (A M V X b : Rat) :=
  let endpt := b-A/M
  if b-V<X ∧ V<endpt then max (M*(1/endpt)) (A*max 0 (1/X-0)/V)
  else if V<endpt then max (A*(1/V)/(b-V)) (M*(1/endpt)) else M*(1/V)

def other0 (A M V X b : Rat) :=
  let endpt := b-A/M
  if b-V<X ∧ V<endpt then max ((1/endpt)/(1+A/M)) (1/(1+X)/V)
  else (1/V)/(1+b-V)

theorem zeroTerms (v : Row) (e : Rat) :
    let b := 1-(v.m+e)/2
    let X := 1-v.V-v.p
    let g := load v e 0 v.p0
    g.c = max (1+max (v.p0/v.w) (v.p/v.V)) (max (1/b) (other0 v.a v.m v.V X b)) ∧
    g.cap = max (tiny0 v) (max (large0 v.a v.m v.V X b) (v.m/b)) := by
  have sub (x : Rat) : x-0=x := by grind
  have mx : max (0:Rat) 1=1 := by change (if (0:Rat)≤1 then (1:Rat) else 0)=1; split <;> grind
  have n : ¬(0:Rat)<0 := by grind
  dsimp only [load,tiny0,large0,other0]
  simp only [Rat.zero_mul,n,if_false,if_true,sub,mx]
  exact ⟨trivial,trivial⟩

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.zeroGuards
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.zeroTerms
