/- Derived from Revenue.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRoute
noncomputable section
open Classical
namespace FixGraph.Front.Route
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {r : Int}
variable {i j k x y : V} {π : V → V} {τ : V → V → Rat}

variable {S : V → Prop}

def freeMass (G : Graph V) (r : Int) (π : V → V) (j : V) : Int :=
  debt G (cell π j)-2*(r-1)*(size (cell π j)-r)

def net (G : Graph V) (P : V → Prop) (r : Int) (π : V → V) (j x : V) : Int :=
  r-1-size (extra G P π j)-size (misses G (sole G P j) x)

theorem freeNonneg (F : Frame G P r) (π : V → V) (j : V) : 0 ≤ freeMass G r π j :=
  Int.sub_nonneg_of_le (debtLow F _)

theorem cellSplit (w : cheapest G P π) (j x : V) :
    I (cell π j x) = I (sole G P j x)+I (extra G P π j x) := by
  by_cases p : sole G P j x
  · have h : cell π j x := p.2 _ (w x).1 (w x).2.1
    simp [I,extra,p,h]
  · simp [I,extra,p]

theorem before (G : Graph V) (S : V → Prop) :
    debt G S ≤ size S*(size S-1) := by
  have h : onS S (fun _ => 1) ≤ onS S (deg G S) := by
    apply onMono;intro x a
    rw [degSize]
    have u := single (fun y => nn (S y ∧ G.adj x y)) x
    rw [pos (show S x ∧ G.adj x x from ⟨a,G.refl x⟩)] at u
    exact u
  rw [onConst,Int.mul_one] at h
  unfold debt vol
  grind

theorem rawQuota (F : Frame G P r) (w : cheapest G P π) (j : V) (ext : ∀ x, S x → π x ≠ j) :
    2*onS S (net G P r π j) ≤ freeMass G r π j + size S*(size S-1) := by
  let W := fun x => cell π j x ∨ S x
  have z : ∀ x, I (W x) = I (cell π j x)+I (S x) :=
    unionCut fun x p q => ext x q p
  have l := debtLow F W
  rw [cutSize z,debtCut z] at l
  have b := before G S
  have u : onS S (fun x => size (misses G (cell π j) x)) ≤
      onS S (fun x => size (misses G (sole G P j) x) + size (extra G P π j)) := by
    apply onMono;intro x _
    rw [missCut (cellSplit w j)]
    exact Int.add_le_add_left (sizeMono fun _ p => p.1) _
  rw [onAdd,onConst] at u
  unfold net freeMass
  rw [onSub,onConst]
  grind

def fees (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (i j : V) : Int := sum (fun x => size (charge G P r τ π i j x))

theorem oneFee (F : Frame G P r) (M : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (i x y : V) :
    onS P (fun j => I (charge G P r τ π i j x y)) =
      I (cell π i x)*I (misses G (cell π i) x y) := by
  by_cases u : cell π i x ∧ cell π i y ∧ ¬G.adj x y
  · let j := dest G P r τ i x y
    have a : charge G P r τ π i j x y := ⟨u.1,u.2.1,u.2.2,rfl⟩
    have pj := (pay F M gate w a).1
    have z : size (fun k => P k ∧ charge G P r τ π i k x y) = size (fun k => k=j) := by
      apply szEq; intro k
      constructor
      · exact fun v => v.2.2.2.2.symm
      · intro eq;subst k;exact ⟨pj,a⟩
    rw [onI,z,show size (fun k => k=j) = 1 from sing j,pos u.1,pos (show misses G (cell π i) x y from ⟨u.2.1,u.2.2⟩)]
    decide
  have n : ∀ j, ¬charge G P r τ π i j x y := fun _ v => u ⟨v.1,v.2.1,v.2.2.1⟩
  have zz : onS P (fun j => I (charge G P r τ π i j x y)) = onS P (fun _ => 0) :=
    onEq fun j _ => neg (n j)
  rw [zz,onConst,Int.mul_zero]
  by_cases h : cell π i x
  · rw [neg (show ¬misses G (cell π i) x y from fun v => u ⟨h,v.1,v.2⟩),Int.mul_zero]
  rw [neg h,Int.zero_mul]

theorem allFees (F : Frame G P r) (M : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (i : V) :
    onS P (fees G P r τ π i) = debt G (cell π i) := by
  unfold fees
  rw [onSum,debtSum]
  apply eq;intro x
  unfold size
  rw [onSum,←mul]
  exact eq (oneFee F M gate w i x)

theorem unavoidable (F : Frame G P r) (M : cap G (allV V) r)
    (hr : 999 ≤ r) (numV : num V = r*r+1)
    (gate : Gates G P r τ) (w : cheapest G P π) :
    ∃ j, P j ∧ freeMass G r π j < onS P (fun i => fees G P r τ π i j) := by
  have total : onS P (fun i => size (cell π i)) = num V := by
    unfold size
    rw [onSum P (fun i x => I (cell π i x))]
    have u (x : V) : onS P (fun i => I (cell π i x)) = 1 := by
      rw [onI]
      have s : size (fun i => P i ∧ cell π i x) = size (fun i => i=π x) := by
        apply szEq;intro i
        constructor
        · exact fun p => Eq.symm p.2
        · rintro rfl
          exact ⟨(w x).1,rfl⟩
      exact s.trans (sing (π x))
    rw [eq u, const,Int.mul_one]
  apply Classical.byContradiction; intro no
  have t : onS P (fun j => onS P (fun i => fees G P r τ π i j)) ≤
      onS P (freeMass G r π) := by
    apply onMono; intro j pj
    exact Int.not_lt.mp fun q => no ⟨j,pj,q⟩
  have same : onS P (fun i => onS P (fees G P r τ π i)) =
      onS P (fun i => debt G (cell π i)) := onEq fun i _ => allFees F M gate w i
  unfold freeMass at t
  rw [←onSwap P P (fees G P r τ π),same,onSub,onMul,onSub,total,numV,onConst,F.order] at t
  rw [show r*r+1-r*r=1 by omega,Int.mul_one] at t
  omega

set_option pp.fullNames true in
#print axioms rawQuota
set_option pp.fullNames true in
#print axioms unavoidable
end FixGraph.Front.Route
