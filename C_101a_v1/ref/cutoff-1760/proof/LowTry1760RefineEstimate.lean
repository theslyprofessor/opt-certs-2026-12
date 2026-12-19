/- Derived from RefineEstimate.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760GlobalFee
import LowTry1760TightLoad
import LowTry1760FeeEnds
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop} {F : Graph (V × U)}
variable {r k : Int} {w : V → Rat} {ρ R M x eta e A d u : Rat} {v : Row}

def refinePrice (v : Row) (M e u K x eta A : Rat) :=
  let H := load v e 0 v.p0
  let Q := Qload H (1+x-u) A
  let land := M*min (v.a*Q) (H.cap*A)
  let f := err v M e u K
  min (min (max (sq x) (sq (eta+land)) + e*(sq (K+M*Q)-K))
    (max (f x) (max (f (-eta)) (f 0))))
    (min (affCost M e u K land H.c 0 x eta)
      (affCost M e u K land H.base (max 0 (H.perA-H.base)*A) x eta))

omit [Space V] [Space U] in
theorem loadMono (guard : ZeroGuards v e) (hd : d ≤ x) (u A : Rat) :
    Qload (load v e 0 v.p0) (1+d-u) A ≤ Qload (load v e 0 v.p0) (1+x-u) A := by
  have b : 1+d-u ≤ 1+x-u := by grind
  have a := Rat.mul_le_mul_of_nonneg_left b (positiveTerms guard).2
  have c := Rat.mul_le_mul_of_nonneg_left b (baseNonneg guard)
  unfold Qload
  apply leMinCaps
  · exact Rat.le_trans (minCaps _ _).1 a
  · apply Rat.le_trans (minCaps _ _).2
    grind

omit [Space V] [Space U] in
theorem feeAt (v : Row) (M e u K d : Rat) :
    let z := M*(load v e 0 v.p0).c*(1+d-u)
    feeNumer 1 d (-d) (v.a*z) z K e = err v M e u K d := by
  intro z
  have b : sq (-d+v.a*z)=sq (d-v.a*z) := by unfold sq; grind
  change feeNumer 1 d (-d) (v.a*z) z K e =
    max (sq d) (sq (d-v.a*z)) + e*(sq (K+z)-K)
  simp only [feeNumer,Rat.one_mul,b,show sq 1=1 from Rat.one_mul _]

omit [Space V] [Space U] in
theorem feeEnvelope (v : Row) (M u K : Rat) (lo : -eta ≤ d) (hi : d ≤ x) (pe : 0 ≤ e) :
    err v M e u K d ≤ max (err v M e u K x)
      (max (err v M e u K (-eta)) (err v M e u K 0)) := by
  let f := err v M e u K
  have h := maxBoth (f x) (max (f (-eta)) (f 0))
  have j := (maxBoth (f (-eta)) (f 0)).1
  apply Rat.le_trans (feeEnds lo hi pe v M u K)
  change (if f x≤f (-eta) then f (-eta) else f x) ≤ max (f x) (max (f (-eta)) (f 0))
  split
  · exact Rat.le_trans j h.2
  · exact h.1

/-- Both arguments of the minimum in refineJ apply to the same copy
graph. The load bound here is evaluated at the actual d, prior to
loosening it at x. -/
theorem refinedBudget (price : subunion G P L W r w F)
    (guard : ZeroGuards v e) (space : k+size L ≤ r) (small : 1 ≤ k)
    (large : 1 ≤ M) (caps : ∀ i, L i → M*w i ≤ 1)
    (hρ : (num U:Rat)*ρ=R) (unit : (r:Rat)*R=1) (nn : 0 ≤ R) (re : R ≤ e)
    (actualD : d=((size W-k*r:Int):Rat)*R) (lo : -eta ≤ d) (hi : d ≤ x)
    (sum : 0 ≤ rows L w ∧ rows L w ≤ Qload (load v e 0 v.p0) (1+d-u) A)
    (land : 0 ≤ deficit G P L r w*R ∧
      deficit G P L r w*R ≤ min (v.a*Qload (load v e 0 v.p0) (1+d-u) A)
      ((load v e 0 v.p0).cap*A)) :
    globalGap G F W r k M ρ ≤ refinePrice v M e u (k:Rat) x eta A := by
  let H := load v e 0 v.p0
  let q := fun y => Qload H (1+y-u) A
  have pm : 0 ≤ M := by grind
  have ca := Rat.le_of_lt guard.pos
  have mc := Rat.mul_nonneg pm sum.1
  have md := Rat.mul_nonneg pm land.1
  have inc : q d ≤ q x := loadMono guard hi u A
  have smallQ : q d ≤ H.c*(1+d-u) := (minCaps _ _).1
  have sd : deficit G P L r w*R ≤ v.a*q d :=
    Rat.le_trans land.2 (minCaps _ _).1
  have tight : deficit G P L r w*R ≤ min (v.a*q x) (H.cap*A) :=
    leMinCaps (Rat.le_trans sd (Rat.mul_le_mul_of_nonneg_left inc ca))
      (Rat.le_trans land.2 (minCaps _ _).2)
  refine leMinCaps ?_ ?aff
  case aff =>
    let width := M*min (v.a*q x) (H.cap*A)
    have bound (c b : Rat) (hc : q d ≤ c*(1+d-u)+b) :
        globalGap G F W r k M ρ ≤ affCost M e u (k:Rat) width c b x eta := by
      have q1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans sum.2 hc) pm
      have q2 := Rat.mul_le_mul_of_nonneg_left tight pm
      have a := globalFee price space small large caps hρ unit nn re
        (x:=d) (eta:=-d) (by rw [←actualD]; exact Rat.le_refl) (by grind)
        ⟨mc,q1⟩ ⟨md,q2⟩
      simp only [feeNumer,Rat.one_mul,show sq 1=1 from Rat.one_mul _] at a
      exact Rat.le_trans a (affEnds lo hi (Rat.le_trans nn re) M u (k:Rat) width c b)
    exact leMinCaps (bound H.c 0 (by rw [Rat.add_zero]; exact smallQ))
      (bound _ _ (minCaps _ _).2)
  apply leMinCaps
  · have q1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans sum.2 inc) pm
    have q2 := Rat.mul_le_mul_of_nonneg_left tight pm
    have a := globalFee price space small large caps hρ unit nn re
      (x:=x) (eta:=eta) (by rw [←actualD]; exact hi) (by rw [←actualD]; exact lo)
      ⟨mc,q1⟩ ⟨md,q2⟩
    simp only [feeNumer,Rat.one_mul,show sq 1=1 from Rat.one_mul _] at a
    exact a
  · let z := M*H.c*(1+d-u)
    have q1 : M*rows L w ≤ z := by
      unfold z
      rw [Rat.mul_assoc]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans sum.2 smallQ) pm
    have q2 : M*(deficit G P L r w*R) ≤ v.a*z := by
      have k := Rat.mul_le_mul_of_nonneg_left
        (Rat.le_trans sd (Rat.mul_le_mul_of_nonneg_left smallQ ca)) pm
      unfold z
      grind
    have a := globalFee price space small large caps hρ unit nn re
      (x:=d) (eta:=-d) (by rw [←actualD]; exact Rat.le_refl) (by grind)
      ⟨mc,q1⟩ ⟨md,q2⟩
    apply Rat.le_trans _ (feeEnvelope v M u (k:Rat) lo hi (Rat.le_trans nn re))
    rw [←feeAt v M e u (k:Rat) d]
    exact a

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.refinedBudget
