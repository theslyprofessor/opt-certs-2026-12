/- Derived from SevenService.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenWindow
import LowTry1760SingleList
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement FixGraph.Front.Extension
set_option maxHeartbeats 6200000
set_option maxRecDepth 62000

variable {V : Type} [Space V] {S T P W : V → Prop} {x l i j : V}
variable {G : Graph V} {B : V → V → Prop} {s u : V → Rat}
variable {z E H L R : Rat}

def miniLoss (S : V → Prop) (B : V → V → Prop) (s : V → Rat) (R : Rat) (i : V) :=
  if S i then 0 else lossAt B s R i

theorem listsAfter (v : Served W s R L) (p : 0 ≤ R)
    (parts : IsSplit W P B)
    (hx : P x) (ord : ∀ i, T i → ¬S i → P i)
    (pu : ∀ i, P i → 0 ≤ u i) (ub : rows P u ≤ H-E)
    (own : z ≤ FixGraph.Front.Extension.missed G (B x) R l)
    (other : ∀ i, P i → i≠x → H-u i ≤ FixGraph.Front.Extension.missed G (B i) R l) :
    ListWindow P T S x (available G (fun v => v=l) B s R) (miniLoss S B s R) u z E H L := by
  have nn := fun i hi => v.part p parts (i:=i) hi
  have pp : 0 ≤ L := Rat.le_trans (nn x hx) (v.localLoss p parts hx)
  refine ⟨hx,ord,pu,ub,?_,?_,?_,?_,?_⟩
  · intro i ti
    by_cases h : S i
    · rw [miniLoss,if_pos h]; exact Rat.le_refl
    rw [miniLoss,if_neg h]
    exact nn i (ord i ti h)
  · intro i ti
    by_cases h : S i
    · rw [miniLoss,if_pos h]; exact pp
    rw [miniLoss,if_neg h]
    exact v.localLoss p parts (ord i ti h)
  · intro i j ti tj ne
    unfold miniLoss
    by_cases a : S i
    · rw [if_pos a,Rat.zero_add]
      split
      · exact pp
      · exact v.localLoss p parts (ord j tj (by assumption))
    have qi := ord i ti a
    rw [if_neg a]
    by_cases b : S j
    · rw [if_pos b,Rat.add_zero]; exact v.localLoss p parts qi
    rw [if_neg b]
    exact Rat.le_trans (poolTwo nn qi (ord j tj b) ne) (v.subset p parts (fun _ h => h))
  · intro i _ si ix
    rw [miniLoss,if_neg si,ix]
    exact Rat.le_trans (show z-lossAt B s R x ≤ FixGraph.Front.Extension.missed G (B x) R l-lossAt B s R x by grind)
      (v.oneWidth p parts hx G l)
  intro i ti si ix
  have pi := ord i ti si
  rw [miniLoss,if_neg si]
  have := other i pi ix
  exact Rat.le_trans (show H-u i-lossAt B s R i ≤ FixGraph.Front.Extension.missed G (B i) R l-lossAt B s R i by grind)
    (v.oneWidth p parts pi G l)

theorem oneAngle {σ e U h : Rat} (pe : 0 < 2*σ-e)
    (ub : rows P (FixGraph.Front.Extension.surplus G B R) ≤ U+h) :
    rows P (fun i => FixGraph.Front.Extension.surplus G B R i/(2*σ-e)) ≤ 1-z-e-(baseWidth σ e U h-z) := by
  apply canR pe
  have c : rows P (fun i => FixGraph.Front.Extension.surplus G B R i/(2*σ-e))*(2*σ-e)=rows P (FixGraph.Front.Extension.surplus G B R) := by
    rw [←qRight]
    exact qEq fun _ _ => Rat.div_mul_cancel (by grind)
  have f : (U+h)/(2*σ-e)*(2*σ-e)=U+h := Rat.div_mul_cancel (by grind)
  unfold baseWidth
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.listsAfter
