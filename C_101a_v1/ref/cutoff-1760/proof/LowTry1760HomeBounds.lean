/- Derived from HomeBounds.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760JointCosts
import LowTry1760ReturnCopies
import LowTry1760EnergyBudget
import LowTry1760FirstTwo

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V : Type} [Space V] {G H : Graph V} {P S W : V → Prop}

def homes (G : Graph V) (W P S : V → Prop) (x : V) :=
  ∃ i, S i ∧ home G W P i x

theorem homeSplit (G : Graph V) (W : V → Prop) (ss : ∀ i, S i → P i) :
    IsSplit (homes G W P S) S (home G W P) := by
  apply IsSplit.ofCounts
  intro x
  let E := fun i => S i ∧ home G W P i x
  change size E = _
  by_cases t : homes G W P S x
  · rw [pos t]
    obtain ⟨i,p,q⟩ := t
    have n := single (fun j => nn (E j)) i
    rw [pos (show E i from ⟨p,q⟩)] at n
    have l : size E ≤ 1 := szLeOne fun a b u v => v.2.2.2 a (ss a u.1) u.2.2.1
    exact Int.le_antisymm l n
  · rw [neg t]
    have h (j : V) : ¬E j := fun uj => t ⟨j,uj⟩
    unfold size
    rw [eq (fun j => neg (h j)),const,Int.mul_zero]

theorem cliqueHome (h : Best G W P) (i : V) (pi : P i) : clique G (home G W P i) := by
  intro x y a b
  exact (rowExchange h pi a.1 a.2).2 y b.1 b.2

theorem homeDebts (h : Best G W P)
    (monoG : ∀ x y, W x → W y → H.adj x y → G.adj x y) :
    debtIn H P (home G W P) ≤ vol G W - vol H W := by
  let C := home G W P
  let X := homes G W P P
  have s : IsSplit X P C := homeSplit G W (fun _ hi => hi)
  have sub (x : V) (p : X x) : W x := by
    obtain ⟨_,_,u⟩ := p
    exact u.1
  have back := s.restore (H:=H) (G:=G) (fun _ _ a b => monoG _ _ (sub _ a) (sub _ b))
  have upper : vol G X - vol H X ≤ vol G W - vol H W := by
    unfold vol
    rw [←onSub,←onSub]
    apply mono
    intro x
    by_cases hx : X x
    · rw [pos hx,pos (sub _ hx),Int.one_mul,Int.one_mul]
      exact localDiff sub monoG x hx
    rw [neg hx,Int.zero_mul]
    by_cases hw : W x
    · have n : deg H W x ≤ deg G W x := by
        rw [degSize,degSize]
        exact sizeMono fun y p => ⟨p.1,monoG x y hw p.1 p.2⟩
      rw [pos hw,Int.one_mul]
      change 0 ≤ deg G W x-deg H W x
      omega
    rw [neg hw,Int.zero_mul]
    exact Int.le_refl _
  have none (i : V) (p : P i) : debt G (C i) = 0 := by
    rw [debt,cliqueVol (cliqueHome h i p),Int.sub_self]
  have z : debtIn G P C = 0 := by
    rw [debtIn,onEq (g:=fun _ => 0) none,onConst,Int.mul_zero]
  rw [z,Int.zero_add] at back
  exact Int.le_trans back upper

theorem multiBound (h : Best G W P) : size (multi G W P) ≤ over G W P := by
  have a : onS (multi G W P) (fun _ => 1) ≤ onS (multi G W P) (fun y => deg G P y-1) :=
    onMono fun _ p => by have := p.2; omega
  rw [onConst,Int.mul_one,←overMulti h] at a
  exact a

theorem homeBalance (h : Best G W P) (r : Int) :
    shortage P (home G W P) r =
      surplus P (home G W P) r + size (multi G W P) - (size W-size P*r) := by
  have s := homeSplit G W (P:=P) (S:=P) (fun _ p => p)
  have h1 := s.balance r
  rw [←s.total] at h1
  have h2 := partSize h
  omega

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.homeDebts
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.homeBalance
