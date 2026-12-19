/- Derived from PairMass.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ServeMass
import LowTry1760Wanted

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4800000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W X Q : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l s : V → Rat} {F : V → V → Rat}
variable {ρ e U d D η : Rat} {i j x y : V}

theorem Ledger.singleCap (a : Ledger G P L W A H ρ e v l F) (pi : P i) (x : V) :
    F i x ≤ collected P F x :=
  pointPool (fun k p => a.nn k p x) pi

theorem Ledger.pointNN (a : Ledger G P L W A H ρ e v l F) (x : V) :
    0 ≤ collected P F x :=
  qNonneg fun k p => a.nn k p x

theorem primaryAway (split : IsSplit (allV V) P (primary G P L A H))
    (pj : P j) (ti : heavyLabels P L i) (ne : i ≠ j)
    (hx : primary G P L A H j x) : ¬ H i x := by
  intro mem
  have own : primary G P L A H i x := by simpa [primary,ti.2] using mem
  exact ne (split.unique ti.1 pj own hx)

def required (P L Q : V → Prop) (i : V) := heavyLabels P L i ∧ Q i

theorem Ledger.twoWidths (a : Ledger G P L W A H ρ e v l F)
    (split : IsSplit (allV V) P (primary G P L A H))
    (pj : P j) (hx : primary G P L A H j x) (hy : primary G P L A H j y)
    (bad : collected P F x + collected P F y < v.s)
    (p : 0 ≤ ρ) (o : ∀ i, Q i → i≠j)
    (ri : required P L Q i) :
    1-2*v.s-e-erode (drift H ρ) (surplus G H ρ) (2*v.s-e) i ≤
      (size (allowedSet G (fun w => w=x ∨ w=y) H i):Rat)*ρ := by
  have ux := a.singleCap ri.1.1 x
  have uy := a.singleCap ri.1.1 y
  have px := a.pointNN x
  have py := a.pointNN y
  have k := a.heavy i ri.1
  unfold heavyEarned at k
  dsimp only at k
  rw [allowedTwo]
  exact heavyPair p (γ:=heavyShift G H ρ e v.s i) rfl k.toEarned
    (primaryAway split pj ri.1 (o i ri.2) hx)
    (primaryAway split pj ri.1 (o i ri.2) hy) (by grind) (by grind)

theorem Ledger.pairMass (a : Ledger G P L W A H ρ e v l F)
    (split : IsSplit (allV V) P (primary G P L A H))
    (pj : P j) (hx : primary G P L A H j x) (hy : primary G P L A H j y)
    (bad : collected P F x + collected P F y < v.s)
    (p : 0 ≤ ρ) (o : ∀ i, Q i → i≠j)
    (ri : required P L Q i)
    (t : IsSplit W (heavyLabels P L) H)
    (debits : Pool (heavyLabels P L) (drift H ρ) (unpaid G H ρ) (surplus G H ρ) ρ U d)
    (served : Served W s ρ (D+d))
    (pa : 0 < 2*v.s-e) (cut : 2*v.s-e ≤ 1-ρ)
    (ep : 0 ≤ e) (hn : 0 ≤ η) (b : -η ≤ d)
    (pd : 0 < pairD v.s e U η D) :
    ∃ π, LossMixture (required P L Q) (pairD v.s e U η D) (1-2*v.s-e)
      (available G (fun w => w=x ∨ w=y) H s ρ) π :=
  served.simplex p t (fun _ h => h.1) debits pa cut ep hn b pd
    (fun _ h => a.twoWidths split pj hx hy bad p o h) ri

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.pairMass
