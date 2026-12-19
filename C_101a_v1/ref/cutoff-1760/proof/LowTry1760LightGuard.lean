/- Derived from LightGuard.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760StopW
import LowTry1760CapBasics

/-! Extract all numerical assumptions on light credits from rowOK.
    The floor multiplier uses the original row parameters. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4100000

def factorL (v : Row) := 1/(1-v.w-v.p0)
def extraL (v : Row) := v.a*(factorL v-1)

structure LightGuard (v : Row) (e : Rat) : Prop where
  pa : 0 < v.a
  pw : 0 < v.w
  pq : 0 < v.q
  uq : v.q ≤ 1
  pQ : 0 < v.Q
  low : v.w < lower v e
  high : lower v e ≤ v.l
  pFull : v.q/2+extraL v+2*e < v.l
  pDisc : v.Q/2+extraL v+2*e < lower v e
  full : v.a < v.q*(v.l+v.a-e-v.q/2)
  alt : lower v e = v.l ∨
    2*v.a*lower v e + v.a*v.a/2 < v.Q*(lower v e-e-v.Q/2)+saved v e
  scale : 0 < 1-v.w-v.p0
  upper : 1-v.w-v.p0 < 1
  safe : v.w+v.a*factorL v < v.s
  sigma : e < 2*v.s
  top : 2*v.s < 1

theorem lightGuard {v : Row} {R prev : Nat} {tail : Rat}
    (ok : rowOK v R prev tail = true) : LightGuard v (1/(R:Rat)) := by
  have pos := (rowGuards v ok).2.2.1
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse] at ok
  have g := ok.1.1.1.1
  obtain ⟨_,Q,_,_,lo,hi,test,pd,_,nr,_,_,_,_,pa,_,_,w,_,_,_,pq,uq,
    _,_,ps,top,ep,_,_,_,_,_,full,pf,_,safe,_⟩ := g
  clear ok
  have rpos : 0 < R := by omega
  have pe : 0 ≤ 1/(R:Rat) := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr rpos))
  refine ⟨pa,w,pq,by grind,by grind,lo,hi,?_,pd,full,test,pos,by grind,safe,ps,top⟩
  unfold extraL factorL
  grind

variable {v : Row} {e : Rat}

theorem LightGuard.factor (g : LightGuard v e) : factorL v*(1-v.w-v.p0)=1 :=
  Rat.div_mul_cancel (by have := g.scale; grind)

theorem LightGuard.above (g : LightGuard v e) : 1 < factorL v := by
  have h := g.factor
  have s := g.upper
  apply (Rat.mul_lt_mul_right g.scale).mp
  grind

theorem LightGuard.nonneg (g : LightGuard v e) : 0 ≤ extraL v :=
  Rat.mul_nonneg (Rat.le_of_lt g.pa) (by have := g.above; grind)

theorem LightGuard.savings (g : LightGuard v e) (a : lower v e < v.l) :
    0 ≤ discount v e ∧ discount v e ≤ 1-e-v.V-factorL v*v.a-v.Q ∧
    discount v e*(factorL v-1) ≤ v.w := by
  have d : 0 ≤ discount v e := by
    apply Classical.byContradiction
    intro bad
    have eq : lower v e=v.l := by
      unfold lower
      rw [if_pos (show discount v e < 0 by grind)]
    grind
  have pp : 0 < factorL v-1 := by have := g.above; grind
  have eq : v.w/(factorL v-1)*(factorL v-1)=v.w := Rat.div_mul_cancel (by grind)
  have lim : discount v e ≤ v.w/(factorL v-1) := by
    change min (1-e-v.V-v.a*factorL v-v.Q) (v.w/(factorL v-1)) ≤ v.w/(factorL v-1)
    exact (FixGraph.Front.Replacement.minCaps _ _).2
  have bound := Rat.mul_le_mul_of_nonneg_right lim (Rat.le_of_lt pp)
  refine ⟨d,?_,by grind⟩
  change min (1-e-v.V-v.a*factorL v-v.Q) (v.w/(factorL v-1)) ≤ 1-e-v.V-factorL v*v.a-v.Q
  rw [Rat.mul_comm (factorL v) v.a]
  exact (FixGraph.Front.Replacement.minCaps _ _).1

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.lightGuard
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.LightGuard.savings
