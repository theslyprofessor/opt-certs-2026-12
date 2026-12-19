/- Derived from Pressure.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760WindowDemand
import LowTry1760HeavyPool
import LowTry1760LockRow

/-! The same W,H and credits at every use of a prescribed vertex. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 7200000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop} {A H : V → V → Prop}
variable {r prev i : Nat} {u B : Rat} {v : Row} {k : V → Int}

structure Pressure (G : Graph V) (P L W : V → Prop) (A H : V → V → Prop)
    (r prev i : Nat) (B u : Rat) (v : Row) (k : V → Int) (l : V → Rat)
    (F : V → V → Rat) : Prop where
  stop : Stop G P (r:Int) 1760 prev B v i u L
  left : (onS L (fun x => (r:Int)-size (sole G P x)):Rat)/(r:Rat) < B
  light : ∀ x, L x → rowDef G P r x ≤ v.a
  removed : StrongRemoved G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat))
  slots : ∀ x, L x → Places ((r:Int)-size (sole G P x)) (k x) (1-v.w-v.p0)
  opt : LeastDebt G W (heavyLabels P L) H
  parts : IsSplit (allV V) P (primary G P L A H)
  prices : partitionPrices G P L W r i v B u H
  ledger : Ledger G P L W A H (r:Rat)⁻¹ (1/1760) v l F
  added : ∀ j, L j → addedMass A (r:Rat)⁻¹ j ≤ v.a*factorL v
  single : ∀ j x, P j → primary G P L A H j x →
    v.s ≤ missed G (primary G P L A H j) (r:Rat)⁻¹ x →
    size (supportAt G L P x) ≤ 1
  pair : ∀ j x, P j → primary G P L A H j x →
    size (supportAt G L (fun t => P t ∧ t≠j) x) ≤ 1
  balance :
    let ρ := (r:Rat)⁻¹
    let K := ((v.n+i:Nat):Int)
    Pool (heavyLabels P L) (drift H ρ) (unpaid G H ρ) (surplus G H ρ)
      ρ (Replacement.budget v B u K) (((size W-K*(r:Int):Int):Rat)*ρ)

theorem pressureOfLock {plan : List (List Row)}
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1) (frame : Frame G P (r:Int))
    (a : locked G P r plan) :
    ∃ block L W A H prev i B u v k l F, block ∈ plan ∧ v ∈ block ∧
      Pressure G P L W A H r prev i B u v k l F := by
  obtain ⟨block,v,i,u,L,prev,B,m,t,st,left,light,W,A,k,H,rem,slots,opt,parts,prices⟩ := a
  obtain ⟨⟨l,F,ledger⟩,added,singl,pair⟩ := windowDemand hr n frame st.row light rem slots opt.split
  refine ⟨block,L,W,A,H,prev,i,B,u,v,k,l,F,m,t,st,left,light,rem,slots,opt,parts,prices,
    ledger,added,singl,pair,?_⟩
  intro ρ K
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have p : 0 < ρ := Rat.inv_pos.mpr rp
  have unit : ((r:Int):Rat)*ρ=1 := by
    rw [Rat.intCast_natCast]
    exact Rat.mul_inv_cancel _ (by grind)
  apply poolOfSplit frame opt.split (Rat.le_of_lt p) unit prices.1
  have label : size (heavyLabels P L) = K := by
    rw [labelSize frame st.sub,st.count]; unfold K; omega
  rw [label,Rat.intCast_sub,Rat.intCast_mul]
  have eq := congrArg (fun w => (K:Rat)*w) unit
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.pressureOfLock
