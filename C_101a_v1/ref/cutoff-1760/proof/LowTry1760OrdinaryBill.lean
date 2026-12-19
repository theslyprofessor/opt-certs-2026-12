/- Derived from OrdinaryBill.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ResidualBill
import LowTry1760DemandLedger

/-! The common remnant applies simultaneously to a family of active
    light contacts. The index type may encode both a prescribed vertex
    and a label. Its sum is charged once against the budget z. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5000000
set_option maxRecDepth 53000

variable {U V : Type} [Space U] [Space V] {G : Graph V}
variable {P L W : V → Prop} {A H : V → V → Prop}
variable {ρ e j p z : Rat} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {S : U → Prop} {i y : U → V} {M c : U → Rat}

structure ServiceCap (v : Row) (e j p b m : Rat) : Prop where
  nn : 0 ≤ m
  abs : m ≤ (load v e j p).cap
  disc : b < v.l → m ≤ capAt v e j p b

theorem Ledger.ordinaryBill (book : Ledger G P L W A H ρ e v l F)
    (g : LightGuard v e) (pe : 0 ≤ e) (top : 2*v.l < v.V)
    (control : Controlled (lower v e) (highDiscount v e) (capAt v e j p))
    (checked : capOk v e j p = true)
    (lit : ∀ a, S a → L (i a))
    (arrive : ∀ a, S a → visits G (lightPart G P A (i a)) (sole G P (i a)) ρ (l (i a)) (y a))
    (pay : ∀ a, S a → ServiceCap v e j p (l (i a)) (M a))
    (cost : ∀ a, S a → c a ≤ M a*(touches G (sole G P (i a)) ρ (y a)-l (i a)+e))
    (pz : 0 ≤ z) (limit : rows S (fun a => F (i a) (y a)) ≤ z) :
    rows S c ≤ remnant v e j p z := by
  simp only [capOk,decide_eq_true_eq] at checked
  obtain ⟨cap,order,full⟩ := checked
  have pm := Rat.le_trans (Rat.le_of_lt cap) (Rat.le_trans order full)
  have pt := (floorRange g pe g.high).1
  have floor (a : U) (h : S a) : activeFloor v e ≤ F (i a) (y a) := by
    have u := book.lit (i a) (lit a h)
    unfold lightEarned at u
    exact Rat.le_trans (floorRange g pe (book.chosen _ (lit a h)).low).2.1
      (u.toEarned.floor (arrive a h)).1
  rw [remnantEq]
  refine aggregateResidual pt (Rat.mul_nonneg pm pe) (lightPriceNN _ _ _ _ _)
    pz floor limit ?_
  intro a h
  have lab := book.chosen (i a) (lit a h)
  have u := book.lit (i a) (lit a h)
  unfold lightEarned at u
  have rule := u.bonus _ (arrive a h)
  have fz : F (i a) (y a) ≤ z := Rat.le_trans (creditLeSum
    (x:=fun t => F (i t) (y t)) (A:=S)
    (fun t q => Rat.le_trans (Rat.le_of_lt pt) (floor t q)) h) limit
  have px : 0 ≤ touches G (sole G P (i a)) ρ (y a)-l (i a) := by
    have := (arrive a h).2
    grind
  have price := pay a h
  have round := Rat.mul_le_mul_of_nonneg_right price.abs pe
  have part : c a-(load v e j p).cap*e ≤
      M a*(touches G (sole G P (i a)) ρ (y a)-l (i a)) := by
    have := cost a h
    grind
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left part pz)
  by_cases eq : l (i a) = v.l
  · rw [eq] at rule px ⊢
    exact basicBill g pe price.nn price.abs px fz rule
  have sm : l (i a) < v.l := by have := lab.high; grind
  exact discBill g pe sm lab.low (lab.upperDiscount g top sm) control cap price.nn
    (price.disc sm) px fz rule

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.ordinaryBill
