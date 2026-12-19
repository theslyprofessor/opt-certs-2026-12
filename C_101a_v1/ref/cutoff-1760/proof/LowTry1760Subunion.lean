/- Derived from Subunion.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CopyCharge
import LowTry1760AllPortions
import LowTry1760Denominator
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4800000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop} {w : V → Rat} {m : V → Int}
variable {A : V × U → Prop} {r k : Int} {M : Rat}

def pPrice (G : Graph V) (P L W : V → Prop) (w s : V → Rat) :=
  2*pEdges G P L W w s + pairPart G P L w

omit [Space U] in
theorem liftPart (G : Graph V) (P L W : V → Prop) (s : V → Rat)
    (pw : ∀ i, L i → 0 ≤ w i) (large : 1 ≤ M) :
    M*pPrice G P L W w s ≤ pPrice G P L W (fun i => M*w i) s := by
  have adj : pEdges G P L W (fun i => M*w i) s = M*pEdges G P L W w s := by
    unfold pEdges
    rw [←qMul]
    exact qEq fun _ _ => Rat.mul_assoc _ _ _
  have pr : pairPart G P L (fun i => M*w i) = M*M*pairPart G P L w := by
    unfold pairPart
    rw [←qMul]
    apply qEq
    intro i _
    rw [←qMul]
    exact qEq fun _ _ => by grind
  have pp := pairNonneg G P L pw
  have pq := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ M by grind)
    (show 0 ≤ M-1 by grind)) pp
  rw [pPrice,pPrice,adj,pr]
  grind

omit [Space V] [Space U] in
theorem scalePart {n d z R K a p y t x b m : Rat} (hz : n*x=a) (hb : n*(n*b)=d)
    (large : 1 ≤ M) (bill : y ≤ n*(n*p))
    (base : M*p ≤ b + (2*R-2*(K*R+z))*x + (K*R+z)*(K*R+z)-K*R*R +
      R*((K+t)*(K+t)-K)) (defect : m = d-a*a+2*R*n*a-K*(R*n)*(R*n)) :
    M*y ≤ m + (a-K*(R*n)-n*z)*(a-K*(R*n)-n*z)+n*n*R*((K+t)*(K+t)-K) := by
  have left := Rat.mul_le_mul_of_nonneg_left bill (show 0 ≤ M by grind)
  have right := Rat.mul_le_mul_of_nonneg_left base (qSquare n)
  rw [←hz,←hb] at defect
  rw [←hz]
  grind

/-- Every subunion, every admissible multiplier, every nonnegative
class count, all on the same graph. Volumes are ordered. -/
def subunion (G : Graph V) (P L W : V → Prop) (r : Int)
    (w : V → Rat) (F : Graph (V × U)) : Prop :=
  ∀ (A : V × U → Prop), (∀ z, A z → W z.1) →
  ∀ k : Int, 0 ≤ k → k+size L ≤ r →
  ∀ M : Rat, 1 ≤ M → (∀ i, L i → M*w i ≤ 1) →
  let n := (num U:Rat)
  let B := pull G (@Prod.fst V U)
  let d := ((size A-k*(r*num U):Int):Rat)
  let t := rows L (fun i => M*w i)
  let z := n*deficit G P L r (fun i => M*w i)
  M*((vol F A:Rat)-(vol B A:Rat)) ≤ (beta B A (r*num U) k:Rat) +
    (d-z)*(d-z)+n*n*(r:Rat)*(((k:Rat)+t)*((k:Rat)+t)-(k:Rat))

theorem linkedSubunion (frame : Frame G P r) (tangent : Tangents G r)
    (heavy : HasHeavy G P L W) (subL : ∀ i, L i → P i) (n : 0 < num U)
    (pw : ∀ i, L i → 0 ≤ w i) {σ : V → U → V}
    (legal : ∀ a, Legal G P L W (fun x => σ x a))
    (loads : ∀ z, totals (useColumn G L W σ) z ≤ colCap G P L m z)
    (nm : ∀ i, (num U:Rat)*w i=(m i:Rat)) :
    subunion G P L W r w (linked G L σ) := by
  intro A inside k hk enough M large capM
  obtain ⟨s,hw,part⟩ := partLaw n A
  have small (i : V) (li : L i) : 0 ≤ M*w i ∧ M*w i ≤ 1 :=
    ⟨Rat.mul_nonneg (by grind) (pw i li),capM i li⟩
  have b := portionsAll frame tangent heavy subL hk enough (fun i => M*w i)
    small s (fun x _ => part x)
  have cost := weightedCopies inside subL legal loads nm hw
  have q := Rat.le_trans (liftPart G P L W s pw large) b
  dsimp only
  rw [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_mul]
  apply scalePart (scaleSize inside hw) (scaleDebt inside hw G) large cost q
  unfold beta debt
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat]
  grind

omit [Space U] in
/-- One linked graph realizes the cap and the simultaneous family of
subunion inequalities. There is no dependence on any subsequent choice
of decomposition, class count or multiplier. -/
theorem linkedGraph (frame : Frame G P r) (bound : cap G (allV V) r)
    (tangent : Tangents G r) (subL : ∀ i, L i → P i) (heavy : HasHeavy G P L W)
    (pw : ∀ i, L i → 0 ≤ w i) {R : Rat} (pr : 0 < R)
    (pay : ∀ i x, L i → W x → G.adj x i →
      (size (through G P W i x):Rat)/R ≤
      (size (misses G (sole G P i) x):Rat)/R * w i) :
    ∃ (N : Nat) (F : Graph (V × Fin N)), 0 < num (Fin N) ∧
      (∀ x y : V × Fin N, G.adj x.1 y.1 → F.adj x y) ∧
      cap F (fun z => W z.1) (r-size L) ∧ subunion G P L W r w F := by
  obtain ⟨N,m,n,nm,lo,paid⟩ := payRational w pw pr pay
  obtain ⟨σ,legal,prices⟩ := service subL (oneFromHeavy frame subL heavy) lo paid
  refine ⟨N,linked G L σ,n,fun _ _ h => Or.inl h,?_,
    linkedSubunion frame tangent heavy subL n pw legal (columnBound legal lo prices) nm⟩
  exact copyCap bound frame.free subL (fun z : V × Fin N => W z.1) Prod.fst
    (fun a => σ a.1 a.2) (fun z i => legal z.2 z.1 i)

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.linkedGraph
