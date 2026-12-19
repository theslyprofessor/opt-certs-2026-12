/- Derived from SpecialShare.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LightPeak
import LowTry1760WeightedRows
import LowTry1760ActiveLists

/-! A single threshold deduction covers the total excess in one
    special light row, including simultaneous prescribed points. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4800000
set_option maxRecDepth 52000

variable {V : Type} [Space V] {G : Graph V} {P X L W : V → Prop} {A H : V → V → Prop}
variable {v : Row} {ρ e z t b m : Rat} {l f c : V → Rat} {F : V → V → Rat} {i : V}

theorem sharedBase (pt : 0 ≤ t) (pm : 0 ≤ m) (nn : ∀ x, X x → 0 ≤ f x)
    (high : ∀ x, X x → b < c x → c x-b ≤ m*(f x-t)) :
    rows X c ≤ (size X:Rat)*b + m*max 0 (rows X f-t) := by
  let S := fun x => X x ∧ b < c x
  have unpaid : rows X (fun x => c x-b) ≤ rows S (fun x => c x-b) := by
    rw [qRestrict (S:=S) (L:=X) (fun _ h => h.1)]
    apply qMono
    intro x hx
    by_cases p : S x
    · rw [pos p,Rat.intCast_ofNat,Rat.one_mul]
      exact Rat.le_refl
    have h : ¬b < c x := fun u => p ⟨hx,u⟩
    rw [neg p,Rat.intCast_zero,Rat.zero_mul]
    grind
  rw [qSub,qConst,qSub,qConst] at unpaid
  have hi : rows S (fun x => c x-b) ≤ rows S (fun x => m*(f x-t)) :=
    qMono fun x h => high x h.1 h.2
  rw [qSub,qConst,qMul,qSub,qConst] at hi
  have goal : rows S f-(size S:Rat)*t ≤ max 0 (rows X f-t) := by
    by_cases a : ∃ x, S x
    · obtain ⟨x,hx⟩ := a
      have lo : 1 ≤ size S := by
        rw [←sing x]
        exact sizeMono (P:=fun y => y=x) (fun y h => h.symm ▸ hx)
      have l := Rat.intCast_le_intCast.mpr lo
      rw [Rat.intCast_ofNat] at l
      have p := Rat.mul_le_mul_of_nonneg_right l pt
      have cap := partOfPool nn (S:=S) (fun _ h => h.1)
      exact Rat.le_trans (by grind) (maxBoth _ _).2
    have zero : rows S f=rows S (fun _ => 0) :=
      qEq fun x h => False.elim (a ⟨x,h⟩)
    rw [zero,qConst,Rat.mul_zero]
    have p := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz S)) pt
    exact Rat.le_trans (by grind) (maxBoth _ _).1
  have y := Rat.mul_le_mul_of_nonneg_left goal pm
  grind

theorem lightLost (G : Graph V) (P X : V → Prop) (i : V) (pρ : 0 ≤ ρ) :
    (size (sole G P i):Rat)*ρ ≤ (size (safeList G X (sole G P) i):Rat)*ρ +
      rows X (touches G (sole G P i) ρ) := by
  have missed : size (sole G P i) ≤ size (safeList G X (sole G P) i) +
      onS X (deg G (sole G P i)) := by
    unfold deg
    rw [onSwap,onS]
    unfold size
    rw [←add]
    apply mono
    intro y
    rw [onI]
    by_cases a : sole G P i y
    · by_cases yes : ∃ x, X x ∧ G.adj x y
      · obtain ⟨x,h,edge⟩ := yes
        have t : 1 ≤ size (fun x => X x ∧ G.adj x y) := by
          rw [←sing x]
          apply sizeMono (P:=fun z => z=x)
          rintro z rfl
          exact ⟨h,edge⟩
        rw [pos a,Int.one_mul]
        have := FixGraph.nn (safeList G X (sole G P) i y)
        omega
      have d : safeList G X (sole G P) i y :=
        ⟨a,fun x h edge => yes ⟨x,h,G.sym edge⟩⟩
      rw [pos a,pos d,Int.one_mul]
      have := sz (fun x => X x ∧ G.adj x y)
      omega
    rw [neg a,Int.zero_mul,Int.add_zero]
    exact FixGraph.nn _
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr missed) pρ
  rw [Rat.intCast_add] at q
  unfold touches
  rw [qRight,qCast]
  grind

def paidPeak (v : Row) (e z w : Rat) :=
  max 0 (peakSlope v e z)*max 0 (w-peakT v e)

theorem Ledger.specialShare (book : Ledger G P L W A H ρ e v l F)
    (g : LightGuard v e) (pr : 0 ≤ ρ) (pe : 0 ≤ e) (ord : v.Q ≤ v.q)
    (li : L i) (out : ∀ x, X x → ¬lightPart G P A i x)
    (cap : rows X (F i) ≤ z) :
    (size (sole G P i):Rat)*ρ-(size X:Rat)*v.l-paidPeak v e z (rows X (F i)) ≤
      (size (safeList G X (sole G P) i):Rat)*ρ := by
  have nn (x : V) (_ : X x) : 0 ≤ F i x := by
    have q := book.lit i li
    unfold lightEarned at q
    exact q.nn x
  have pt : 0 ≤ peakT v e := by
    have a := g.pFull
    have b : clipN v e ≤ v.q := (minCaps _ _).1
    unfold peakT
    grind
  have lim : rows X (touches G (sole G P i) ρ) ≤ (size X:Rat)*v.l+
      paidPeak v e z (rows X (F i)) := by
    apply sharedBase pt (maxBoth _ _).1 nn
    intro x hx high
    obtain ⟨cost,above⟩ := book.lightClip g pe ord li (out x hx) high
      (Rat.le_trans (creditLeSum nn hx) cap)
    exact Rat.le_trans above (Rat.mul_le_mul_of_nonneg_right (maxBoth _ _).2 (by grind))
  have b := lightLost G P X i pr
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.sharedBase
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.lightLost
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.specialShare
