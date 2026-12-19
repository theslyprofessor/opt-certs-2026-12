/- Derived from SimplexCost.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SimplexRates
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4300000

variable {V U : Type} [Space V] [Space U] {D E : Rat}
variable {H : V → Prop} {m π : V → Rat} {i j : V}

def Priced (H : V → Prop) (π : V → Rat) (a : Rat) (f : V → Rat) :=
  a ≤ rows H (fun t => π t*f t)

variable {a b : Rat} {f g : V → Rat}
theorem Priced.add (p : Priced H π a f) (q : Priced H π b g) :
    Priced H π (a+b) (fun t => f t+g t) := by
  unfold Priced at *
  have k : rows H (fun t => π t*(f t+g t)) = rows H (fun t => π t*f t+π t*g t) :=
    qEq fun t _ => by grind
  rw [k,qAdd]
  grind

theorem Priced.scale (p : Priced H π a f) (nn : 0 ≤ b) :
    Priced H π (b*a) (fun i => b*f i) := by
  unfold Priced at *
  have k : rows H (fun t => π t*(b*f t)) = rows H (fun t => b*(π t*f t)) :=
    qEq fun t _ => by grind
  rw [k,qMul]
  exact Rat.mul_le_mul_of_nonneg_left p nn

theorem LossMixture.const (l : LossMixture H D E m π) (a : Rat) :
    Priced H π a (fun _ => a) := by
  unfold Priced
  rw [qRight,l.prob,Rat.one_mul]
  exact Rat.le_refl

theorem LossMixture.unary (l : LossMixture H D E m π) (hi : H i) (nn : 0 ≤ a) :
    Priced H π (a*(1/m i)) (fun t => a*lowRate D E i t) :=
  Priced.scale (f:=lowRate D E i) (l.one hi) nn

theorem LossMixture.binary (l : LossMixture H D E m π) (hi : H i) (hj : H j)
    (ne : i ≠ j) (nn : 0 ≤ a) :
    Priced H π (a*(1/(m i*m j))) (fun t => a*(lowRate D E i t*lowRate D E j t)) :=
  Priced.scale (f:=fun t => lowRate D E i t*lowRate D E j t) (l.two hi hj ne) nn

private theorem exchange (X : U → Prop) (Y : V → Prop) (F : U → V → Rat) :
    rows X (fun i => rows Y (F i)) = rows Y (fun t => rows X (fun i => F i t)) := by
  change racc X (fun i => rows Y (F i)) Space.points =
    rows Y (fun t => racc X (fun i => F i t) Space.points)
  induction (Space.points (V:=U)) with
  | nil => simp [racc,qConst]
  | cons i rest ih => simp only [racc,ih,qAdd,qMul]

theorem Priced.total {X : U → Prop} {a : U → Rat} {F : U → V → Rat}
    (point : ∀ i, X i → Priced H π (a i) (F i)) :
    Priced H π (rows X a) (fun t => rows X (fun i => F i t)) := by
  have p : rows X a ≤ rows X (fun i => rows H (fun t => π t * F i t)) :=
    qMono point
  rw [exchange X H (fun i t => π t*F i t)] at p
  simp only [qMul] at p
  exact p

/-- Every corner may have its own choice of pricing inequality.
One fixed conflict expansion must be used at all the corners. -/
theorem LossMixture.finish (l : LossMixture H D E m π) (p : Priced H π a f)
    (all : ∀ t, H t → f t < b) : a < b := by
  have active : ∃ t, H t ∧ 0 < π t := by
    apply Classical.byContradiction
    intro h
    have z : rows H π ≤ rows H (fun _ => 0) := by
      apply qMono
      intro i hi
      have n : ¬0 < π i := fun q => h ⟨i,hi,q⟩
      grind
    rw [l.prob,qConst,Rat.mul_zero] at z
    grind
  obtain ⟨t,ht,n⟩ := active
  have u (j : V) (hj : H j) : 0 ≤ π j*b-π j*f j := by
    have := Rat.mul_nonneg (l.nn j hj) (show 0 ≤ b-f j by have := all j hj; grind)
    grind
  have v := atomLoad ht u
  rw [qSub,qRight,l.prob,Rat.one_mul] at v
  have ss := Rat.mul_pos n (show 0 < b-f t by have := all t ht; grind)
  unfold Priced at p
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.binary
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Priced.total
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.finish
