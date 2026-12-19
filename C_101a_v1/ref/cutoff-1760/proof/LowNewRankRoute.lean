/- Derived from RankRoute.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRevenue
import RankBill
import RankDirect

/-! Interface of the rational charge estimates to the chosen routes. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement
open FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5000000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V} {τ : V → V → Rat}
variable {r : Int} {j i : V} {D H : Charges V}

def senders (P : V → Prop) (j i : V) := P i ∧ i ≠ j

structure Types (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (D H : Charges V) : Prop where
  dSymm : ∀ i j x y, D i j x y → D i j y x
  hSymm : ∀ i j x y, H i j x y → H i j y x
  dSub : ∀ i j x y, D i j x y → charge G P r τ π i j x y
  hSub : ∀ i j x y, H i j x y → charge G P r τ π i j x y
  hPrivate : ∀ i j x y, H i j x y → sole G P i x ∨ sole G P i y

theorem Types.incidence (h : Types G P r τ π D H) (j : V) :
    Incidence D (senders P j) (fun x => π x ≠ j) π j ∧
    Incidence H (senders P j) (fun x => π x ≠ j) π j := by
  constructor
  · refine ⟨fun i _ => h.dSymm i j,?_⟩
    intro i hi x y k
    have e : π x=i := (h.dSub i j x y k).1
    exact ⟨fun t => hi.2 (e.symm.trans t),e⟩
  · refine ⟨fun i _ => h.hSymm i j,?_⟩
    intro i hi x y k
    have e : π x=i := (h.hSub i j x y k).1
    exact ⟨fun t => hi.2 (e.symm.trans t),e⟩

def atMost (D H : Charges V) (i j x : V) (e M X : Rat) :=
  (e*(n D i j x:Rat) ≤ M ∧ e*(n H i j x:Rat) ≤ X) ∨
  ((n D i j x:Rat)=0 ∧ e*(n H i j x:Rat) ≤ M)

theorem routedEnvelope (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π)
    (rel : Types G P r τ π D H) (j : V)
    {e t T : Rat} {z β M X : V → Rat} (pe : 0 ≤ e)
    (lo : e*(size (extra G P π j):Rat) < t)
    (range : ∀ i, senders P j i → t ≤ z i ∧ z i ≤ T)
    (pb : ∀ i, senders P j i → 0 < β i)
    (px : ∀ i, senders P j i → 0 ≤ X i)
    (rates : ∀ i, senders P j i → t*(M i*T+X i*z i) ≤ β i*z i*T)
    (bounds : ∀ i, senders P j i → ∀ x, π x = i → atMost D H i j x e (M i) (X i))
    (td : ∀ i, senders P j i → 2*z i ≤ e*τ i j)
    (th : 2*T ≤ e*(top G P r j:Rat)) :
    Envelope (t-e*(size (extra G P π j):Rat))
      (receipts D H (senders P j) j e β) ((freeMass G r π j:Rat)*e*e/2) := by
  obtain ⟨ad,ah⟩ := rel.incidence j
  have nn : 0 ≤ (size (extra G P π j):Rat) := by
    simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr (sz (extra G P π j))
  refine fromIntegerReserve (R:=r-1) (miss:=fun x => size (misses G (sole G P j) x))
    ad ah (fun S sub => rawQuota F w j sub) pe (Rat.mul_nonneg pe nn) lo
    range pb px rates (fun i hi x _ h => bounds i hi x h) ?_ ?_
  · intro i hi x y d
    have u := (pay F K gate w (rel.dSub i j x y d)).2.2.2.1
    exact Rat.le_trans (td i hi) (Rat.mul_le_mul_of_nonneg_left u pe)
  intro i _ x y h
  have u := (pay F K gate w (rel.hSub i j x y h)).2.2.2.2 (rel.hPrivate i j x y h)
  exact Rat.le_trans th (Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr u) pe)

/-- Convert a private contact gain plus the receiver's clique size
    into the two endpoint weights needed by directCross. -/
private theorem contactScore (G : Graph V) (P : V → Prop) (r : Int) (j x y : V)
    {A e : Rat}
    (score : A ≤ e*((gain G P r j x y:Rat)+2*((size (sole G P j):Rat)-((r-1:Int):Rat)))) :
    A ≤ e*(deg G (sole G P j) x:Rat)+e*(deg G (sole G P j) y:Rat) := by
  have a := splitMissing G (sole G P j) x
  have b := splitMissing G (sole G P j) y
  have c : gain G P r j x y+2*(size (sole G P j)-(r-1)) =
      deg G (sole G P j) x+deg G (sole G P j) y := by
    unfold gain
    omega
  have z := congrArg (fun t : Int => (t:Rat)) c
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at z score
  rw [z,Rat.mul_add] at score
  exact score

theorem routedCross (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π)
    (rel : Types G P r τ π D H) (i j : V)
    {e M X A B θ E : Rat}
    (pe : 0 ≤ e) (pm : 0 ≤ M) (px : 0 ≤ X) (pt : 0 < θ)
    (ap : 0 < A) (ab : A ≤ B) (rate : M*B+X*A ≤ θ*A*B)
    (bounds : ∀ x, π x=i → atMost D H i j x e M X)
    (td : A ≤ e*(τ i j+2*((size (sole G P j):Rat)-((r-1:Int):Rat))))
    (th : B ≤ e*((top G P r j:Rat)+2*((size (sole G P j):Rat)-((r-1:Int):Rat))))
    (space : e*e*(onS (cell π i) (deg G (sole G P j)):Rat) ≤ E) :
    sent D H i j e ≤ θ*E := by
  refine directCross (L:=cell π i) (f:=fun x => e*(deg G (sole G P j) x:Rat))
    (rel.dSymm i j) (rel.hSymm i j)
    (fun x y q => (rel.dSub i j x y q).1) (fun x y q => (rel.hSub i j x y q).1)
    pe pm px pt ap ab rate bounds ?_ ?_ ?_ ?_
  · intro x y d
    have u := (pay F K gate w (rel.dSub i j x y d)).2.2.2.1
    have h := Rat.mul_le_mul_of_nonneg_left u pe
    apply contactScore G P r j x y
    grind
  · intro x y p
    have u := (pay F K gate w (rel.hSub i j x y p)).2.2.2.2 (rel.hPrivate i j x y p)
    have h := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr u) pe
    apply contactScore G P r j x y
    grind
  · intro x _
    apply Rat.mul_nonneg pe
    simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr (dn G (sole G P j) x)
  rw [qMul,qCast,←Rat.mul_assoc]
  exact space

end Private617.Rank
#print axioms Private617.Rank.routedEnvelope
#print axioms Private617.Rank.routedCross
