import RatRows
import RankSubset

/-! Conversion between the parent's finite space, rational rows,
    subset averaging and symmetric ordered incidence counts. -/
noncomputable section
open Classical FixGraph FixGraph.Front.Replacement
namespace Private617.Rank
set_option maxHeartbeats 3600000
variable {V : Type} [Space V]

abbrev Charges (V : Type) := V → V → V → V → Prop
def n (A : Charges V) (i j x : V) : Int := size (A i j x)
def N (A : Charges V) (i j : V) : Int := FixGraph.sum (n A i j)
def mass (A : Charges V) (i j : V) (e : Rat) : Rat := (N A i j:Rat)*e*e/2

def everywhere (_ : V) : Prop := True

theorem rowsSwap (L M : V → Prop) (f : V → V → Rat) :
    rows L (fun x => rows M (f x)) = rows M (fun y => rows L (fun x => f x y)) := by
  change racc L (fun x => rows M (f x)) Space.points =
    rows M (fun y => racc L (fun x => f x y) Space.points)
  induction (Space.points (V:=V)) with
  | nil => simp [racc,qConst]
  | cons x xs ih => simp only [racc,ih,qAdd,qMul]

theorem rowsOne (x : V) (f : V → Rat) :
    rows (fun y => y=x) f = f x := by
  have q : rows (fun y => y=x) f = rows (fun y => y=x) (fun _ => f x) :=
    qEq (fun y h => congrArg f h)
  have z : size (fun y => y=x) = 1 := sing x
  rw [q,qConst,z,Rat.intCast_ofNat,Rat.one_mul]

theorem rowsTotal (l : List V) (f : V → Rat) (h : l.Nodup) :
    rows (fun x => x ∈ l) f = total f l := by
  induction l with
  | nil =>
    have z : rows (fun x => x ∈ ([]:List V)) f =
          rows (fun x => x ∈ ([]:List V)) (fun _ => 0) :=
      qEq fun x hx => by simp at hx
    rw [z,qConst,Rat.mul_zero,total]
  | cons x xs ih =>
    have a := List.nodup_cons.mp h
    let S := fun y => y ∈ x::xs
    have pa : ∀ y, y=x → S y := fun y hy => by simp [S,hy]
    have pb : ∀ y, y ∈ xs → S y := fun y hy => by simp [S,hy]
    have w : rows S f = rows (fun y => y=x) f + rows (fun y => y∈xs) f := by
      rw [qRestrict pa,qRestrict pb,←qAdd]
      apply qEq
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · subst y
        rw [pos (show x=x from rfl),neg a.1]
        simp [Rat.add_zero]
      have no : y ≠ x := fun eq => a.1 (eq ▸ e)
      simp [neg no,pos e,Rat.zero_add]
    rw [total,←ih a.2]
    exact w.trans (by rw [rowsOne])

theorem rowsEnvelope {L : V → Prop} {f p : V → Rat} {e s τ A : Rat}
    (quota : ∀ S : V → Prop, (∀ x, S x → L x) →
      2*rows S f ≤ 2*s + (size S:Rat)*e*((size S:Rat)*e-e))
    (unit : ∀ x, L x → 0 ≤ p x ∧ p x ≤ 1)
    (pe : 0 ≤ e)
    (load : rows L (fun x => p x*e) ≤ 2*A)
    (bill : 2*τ*A ≤ rows L (fun x => p x*f x)) :
    Envelope τ A s := by
  let l := (Space.points (V:=V)).filter (fun x => decide (L x))
  have ok : ∀ x, x ∈ l ↔ L x := by
    intro x
    simp [l,Space.complete x]
  have all : (fun x => x∈l) = L := funext fun x => propext (ok x)
  have dn : l.Nodup := Space.unique.filter _
  have subs : AllSubsets l f e s := by
    intro a ha
    have h : a.Nodup := dn.sublist ha
    have q := quota (fun x => x ∈ a) (fun x hx => (ok x).mp (ha.subset hx))
    dsimp only
    rw [←rowsTotal a f h,←rowsTotal a (fun _ => e) h,qConst]
    exact q
  apply envelopeOfSubsets (p:=p) subs (fun x hx => unit x ((ok x).mp hx)) pe
  · rw [←rowsTotal l _ dn,all]
    exact load
  · rw [←rowsTotal l _ dn,all]
    exact bill

theorem totalN (A : Charges V) (i j : V) :
    rows everywhere (fun x => (n A i j x:Rat)) = (N A i j:Rat) := by
  rw [qCast]
  have h : onS everywhere (n A i j) = N A i j := by
    unfold onS N
    apply FixGraph.eq
    intro x
    rw [pos (show everywhere x from trivial),Int.one_mul]
  rw [h]

theorem nZero {A : Charges V} {i j x : V} (h : ∀ y, ¬ A i j x y) :
    n A i j x = 0 := by
  unfold n size
  rw [FixGraph.eq (fun y => neg (h y)),const,Int.mul_zero]

theorem extendCounts (A : Charges V) (i j : V) (L : V → Prop)
    (sub : ∀ x y, A i j x y → L x) (f : V → Rat) :
    rows L (fun x => (n A i j x:Rat)*f x) =
    rows everywhere (fun x => (n A i j x:Rat)*f x) := by
  rw [qRestrict (S:=L) (L:=everywhere) (fun _ _ => trivial)]
  apply qEq
  intro x _
  by_cases t : L x
  · simp [pos t]
  have z := nZero (A:=A) (i:=i) (j:=j) (x:=x) (fun y p => t (sub x y p))
  simp [z]

theorem contactsAcross (A : Charges V) (i j : V)
    (symm : ∀ x y, A i j x y → A i j y x) (f : V → Rat) :
    rows everywhere (fun x => rows (A i j x) f) =
    rows everywhere (fun x => (n A i j x:Rat)*f x) := by
  have u : ∀ x, rows (A i j x) f =
      rows everywhere (fun y => (I (A i j x y):Rat)*f y) :=
    fun x => qRestrict (fun _ _ => trivial) f
  rw [qEq (fun x _ => u x),rowsSwap]
  apply qEq
  intro y _
  have e : rows (A i j y) (fun _ => f y) = (n A i j y:Rat)*f y := qConst _ _
  rw [← e,qRestrict (S:=A i j y) (L:=everywhere) (fun _ _ => trivial)]
  apply qEq
  intro x _
  rw [propext (show A i j x y ↔ A i j y x from ⟨symm x y,symm y x⟩)]

/-- Each ordered pair is present in both orientations. Summing a pair
    lower bound therefore divides the gain by two at exactly one step. -/
theorem incidentGain (A : Charges V) (i j : V) (L : V → Prop)
    (symm : ∀ x y, A i j x y → A i j y x)
    (sub : ∀ x y, A i j x y → L x)
    {f : V → Rat} {g : Rat} (gain : ∀ x y, A i j x y → 2*g ≤ f x+f y) :
    g*(N A i j:Rat) ≤ rows L (fun x => (n A i j x:Rat)*f x) := by
  rw [extendCounts A i j L sub]
  have a (x : V) : (n A i j x:Rat)*(2*g) ≤ (n A i j x:Rat)*f x+rows (A i j x) f := by
    have q := qMono (L:=A i j x) (f:=fun _ => 2*g) (g:=fun y => f x+f y) (gain x)
    rw [qConst,qAdd,qConst] at q
    exact q
  have b := qMono (L:=everywhere) (fun x _ => a x)
  rw [qRight,totalN,qAdd,contactsAcross A i j symm] at b
  grind

end Private617.Rank
#print axioms Private617.Rank.rowsEnvelope
#print axioms Private617.Rank.incidentGain
