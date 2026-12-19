/- Derived from LockRow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Primary
import LowTry1760SpendTwice
import LowTry1760StrongConstruct
import LowTry1760Residual

noncomputable section
open Classical Private617
namespace FixGraph.Front
open Inversion Replacement Extension
set_option maxHeartbeats 10500000
set_option maxRecDepth 64000
variable {V C : Type} [Space V] [Space C]

/-- The same partition and optimum are used on both passes. -/
def partitionPrices (G : Graph V) (P L W : V → Prop) (r i : Nat) (v : Row)
    (B u : Rat) (H : V → V → Prop) : Prop :=
  let K := ((v.n+i:Nat):Int)
  let R := (r:Rat)⁻¹
  let d := ((size W-K*(r:Int):Int):Rat)*R
  let x := tighterX v B u K
  let η := spreadCost v B u x
  let A := min B (1-u+x)
  let amt := refinePrice v v.mult (1/1760) u K x η A
  (debtIn G (heavyLabels P L) H:Rat)*R*R/2 ≤ Replacement.budget v B u K ∧
  d ≤ lastX v B u K ∧ (beta G W (r:Int) K:Rat)*R*R ≤ amt/(v.mult-1) ∧
  1/(r:Rat)-η ≤ d ∧ (onS L (fun j => (r:Int)-size (sole G P j)):Rat)/(r:Rat) ≤ A

def locked (G : Graph V) (P : V → Prop) (r : Nat) (plan : List (List Row)) :=
  ∃ block v i u L prev B, block ∈ plan ∧ v ∈ block ∧
    Stop G P r 1760 prev B v i u L ∧
    (onS L (fun x => (r:Int)-size (sole G P x)):Rat)/(r:Rat) < B ∧
    (∀ x, L x → rowDef G P r x ≤ v.a) ∧
    ∃ W A k H, StrongRemoved G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)) ∧
      (∀ x, L x → Places ((r:Int)-size (sole G P x)) (k x) (1-v.w-v.p0)) ∧
      LeastDebt G W (heavyLabels P L) H ∧
      IsSplit (allV V) P (primary G P L A H) ∧
      partitionPrices G P L W r i v B u H

theorem lockRow (c : V → V → C) (s : ∀ x y, c x y = c y x) (j : C) (r : Nat)
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1)
    (colors : num C = (r:Int)) (caps : ∀ i, cap (layer c s i) (allV V) (r:Int))
    {P : V → Prop} {plan : List (List Row)} (frame : Frame (layer c s j) P r)
    (alt : narrowed (layer c s j) P r plan) :
    locked (layer c s j) P r plan := by
  obtain ⟨block,v,i,u,L,prev,B,q,z,h,t,b,test⟩ := alt
  have tg := layerTangents c s j colors caps
  obtain ⟨W,A,k,rem,slots⟩ := strongStopW hr frame (caps j) h b
  have dx := removedUpper hr frame (caps j) tg h test b rem.toRemoved slots
  have act : actual (layer c s j) P L W r v := ⟨A,k,rem.toRemoved,slots⟩
  obtain ⟨H,opt,_,_⟩ := minimumWindow hr frame (caps j) tg h b act
  obtain ⟨pr,d,bt⟩ := spendTwice hr n frame (caps j) tg h b act t opt (Rat.le_of_lt dx)
  have sm := Rat.le_trans d (minCaps _ _).1
  obtain ⟨fee,lo⟩ := lowWindow hr n frame h rem.toRemoved slots t _ sm
  exact ⟨block,v,i,u,L,prev,B,q,z,h,t,b,W,A,k,H,rem,slots,opt,
    primarySplit rem.toRemoved opt.split,pr,d,bt,lo,fee⟩

end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.lockRow
