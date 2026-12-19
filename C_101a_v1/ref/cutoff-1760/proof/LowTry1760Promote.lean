/- Derived from Promote.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowNewSeed
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

open Private617

/-- Internal doubles are those having no pivot in the light set L. -/
def held (G : Graph V) (P L : V → Prop) (x : V) :=
  deg G P x = 2 ∧ ∀ i, L i → ¬G.adj x i

/-- A double with exactly one light support, the specified pivot j. -/
def newly (G : Graph V) (P L : V → Prop) (j x : V) :=
  deg G P x = 2 ∧ G.adj x j ∧ ∀ i, L i → i≠j → ¬G.adj x i

theorem more {L : V → Prop} {j : V} (G : Graph V) (P : V → Prop) (p : L j) :
    size (held G P (fun v => L v ∧ v≠j)) = size (held G P L) + size (newly G P L j) := by
  apply cutSize;intro x
  by_cases t : G.adj x j
  · have z : ¬ held G P L x := fun h => h.2 j p t
    have h : held G P (fun v => L v ∧ v≠j) x ↔ newly G P L j x :=
      ⟨fun a => ⟨a.1,t,fun v l n => a.2 v ⟨l,n⟩⟩,fun a => ⟨a.1,fun v q => a.2.2 v q.1 q.2⟩⟩
    rw [neg z,Int.zero_add,h]
  · have z : ¬ newly G P L j x := fun h => t h.2.1
    have h : held G P (fun v => L v ∧ v≠j) x ↔ held G P L x := by
      refine ⟨fun a => ⟨a.1,?_⟩,fun a => ⟨a.1,fun v q => a.2 v q.1⟩⟩
      intro i u
      by_cases e : i=j
      · rw [e];exact t
      exact a.2 i ⟨u,e⟩
    rw [neg z,Int.add_zero,h]

/-- The row and its actual light pivots, including the passed cumulative price. -/
structure Stop (G : Graph V) (P : V → Prop) (r : Int)
    (R prev : Nat) (A : Rat) (v : Row) (i : Nat) (u : Rat) (L : V → Prop) : Prop where
  row : rowOK v R prev A = true
  checked : fixed v R i A u = true
  reserve : 0 ≤ u ∧ u ≤ 1
  limit : v.n+i < R
  sub : ∀ x, L x → P x
  count : size L = r-((v.n+i:Nat):Int)
  paid : u*(r:Rat) ≤ (size (held G P L):Rat)
  stopped : ∀ j, L j → (size (newly G P L j):Rat) ≤ v.m*(r:Rat)

theorem promoted (h : Frame G P r) {R prev : Nat} {A : Rat} {base : Row}
    {i : Nat} {u : Rat} {L : V → Prop} {ls : List Row}
    (sub : ∀ x, L x → P x) (count : size L = r-((base.n+i:Nat):Int))
    (paid : u*(r:Rat) ≤ (size (held G P L):Rat)) (hr : 1 ≤ r)
    (sched : scheduleOK R prev A base i u ls = true) :
    ∃ v j z T, v ∈ ls ∧ v.n=base.n ∧ v.a=base.a ∧ (∀ x, T x → L x) ∧
        Stop G P r R prev A v j z T := by
  induction ls generalizing i u L with
  | nil =>
    rw [scheduleOK,decide_eq_true_eq] at sched
    have b : size (held G P L) ≤ r := Int.le_trans
      (sizeMono (P:=held G P L) (fun x p => p.1)) h.few
    have z := Rat.intCast_le_intCast.mpr b
    have m := (Rat.mul_lt_mul_right (c:=(r:Rat)) (Rat.intCast_pos.mpr (by omega))).mpr sched
    rw [Rat.one_mul] at m
    grind
  | cons v moreRows ih =>
    rw [scheduleOK] at sched
    simp only [Bool.and_eq_true,decide_eq_true_eq] at sched
    obtain ⟨⟨⟨⟨n,_,a,l,t,k⟩,y⟩,ok⟩,nextRows⟩ := sched
    by_cases w : ∃ j, L j ∧ v.m*(r:Rat) < (size (newly G P L j):Rat)
    · obtain ⟨j,p,b⟩ := w
      let B := fun x => L x ∧ x≠j
      have u1 : size B + 1 = size L := apartOne L _ p
      have u2 : (u+v.m)*(r:Rat) ≤ (size (held G P B):Rat) := by
        unfold B
        rw [more G P p,Rat.intCast_add,Rat.add_mul]
        grind
      obtain ⟨v',j',z',T,m',n',a',s',f'⟩ :=
        ih (L:=B) (fun x q => sub x q.1) (by omega) u2 nextRows
      exact ⟨v',j',z',T,List.mem_cons_of_mem _ m',n',a',fun x q => (s' x q).1,f'⟩
    refine ⟨v,i,u,L,by simp,n,a,fun _ p => p,y,ok,⟨l,t⟩,k,sub,by rw [n];exact count,paid,?_⟩
    intro j p
    have q : ¬ v.m*(r:Rat) < (size (newly G P L j):Rat) := fun q => w ⟨j,p,q⟩
    grind
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.promoted
