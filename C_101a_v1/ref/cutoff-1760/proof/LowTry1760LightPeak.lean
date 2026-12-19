/- Derived from LightPeak.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import ContactPeak
import LowTry1760DemandLedger

noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4300000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {ρ e z : Rat} {v : Row} {i x : V} {A H : V → V → Prop}
variable {l : V → Rat} {F : V → V → Rat}

def clipN (v : Row) (e : Rat) := min v.q (v.l+v.a-e)
def peakT (v : Row) (e : Rat) := v.l-clipN v e/2-extraL v-e
def peakSlope (v : Row) (e z : Rat) := 1-clipN v e/(2*(z+v.a+extraL v))

theorem quotaOrder {R prev : Nat} {tail : Rat} (ok : rowOK v R prev tail = true) :
    v.Q ≤ v.q := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse] at ok
  exact ok.1.1.1.1.2.2.1

theorem Ledger.lightClip (book : Ledger G P L W A H ρ e v l F)
    (g : LightGuard v e) (pe : 0 ≤ e) (ord : v.Q ≤ v.q)
    (li : L i) (out : ¬ lightPart G P A i x)
    (big : v.l < touches G (sole G P i) ρ x) (cap : F i x ≤ z) :
    peakT v e < F i x ∧ touches G (sole G P i) ρ x-v.l ≤
      peakSlope v e z*(F i x-peakT v e) := by
  have a := book.lit i li
  unfold lightEarned at a
  have low := (book.chosen i li).low
  have high := (book.chosen i li).high
  have arrive : visits G (lightPart G P A i) (sole G P i) ρ (l i) x := ⟨out,by grind⟩
  have rule := a.bonus x arrive
  have e0 := g.nonneg
  have pa := g.pa
  have pf := g.pFull
  have pd := g.pDisc
  have pq := g.pq
  have pQ := g.pQ
  have m : 0 ≤ lightQuota v (l i) ∧ lightQuota v (l i) ≤ v.q := by
    unfold lightQuota
    split <;> grind
  have b : 0 < lightDenom v e (l i) ∧
      F i x-lightBase v e (l i)+lightDenom v e (l i) ≤ F i x+v.a+extraL v := by
    unfold lightDenom lightBase lightQuota
    split <;> grind
  have pn : 0 ≤ clipN v e := leMinCaps (by grind) (by grind)
  have c := contactPeak rule m.1 m.2
    (u:=v.l-l i) (by grind) (by grind) b.1 b.2
    (a:=v.l+v.a-e) (by unfold lightBase; grind) (n:=clipN v e) rfl pn
    (p:=z+v.a+extraL v) (by grind) (K:=peakSlope v e z) rfl
  have h : F i x+v.a+extraL v-(v.l+v.a-e)+clipN v e/2=F i x-peakT v e := by
    unfold peakT
    grind
  rw [h] at c
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.lightClip
