/- Derived from CopyPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Copies
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {A : V × U → Prop} {W P L : V → Prop} {G : Graph V}

def cell (A : V × U → Prop) (x : V) (a : U) (z : V) := I (A (x,a) ∧ x=z)

theorem cellTotal (A : V × U → Prop) : totals (cell A) = wt A := by
  funext z
  have h (a : U) : sum (fun x => I (A (x,a) ∧ x=z)) =
      onS (fun x => x=z) (fun x => I (A (x,a))) := by
    apply eq
    intro x
    rw [both,Int.mul_comm]
  unfold totals cell wt size
  rw [swap]
  simp only [h,onOne]

def linked (G : Graph V) (L : V → Prop) (σ : V → U → V) : Graph (V × U) :=
  augmented (pull G Prod.fst) (copyHit G L Prod.fst (fun a => σ a.1 a.2))

omit [Space V] [Space U] in
theorem linkedBill (G : Graph V) (L : V → Prop) (σ : V → U → V)
    (x y : V) (a b : U) (wx : W x) (wy : W y) :
    I ((linked G L σ).adj (x,a) (y,b)) - I (G.adj x y) =
      bill G L W x y (σ x a) (σ y b) := by
  by_cases h : G.adj x y
  · have e : (linked G L σ).adj (x,a) (y,b) := Or.inl h
    rw [pos e,pos h]
    simp [bill,fresh,I,h]
  · have ne : y≠x := by intro p; subst y; exact h (G.refl x)
    simp [linked,augmented,pull,copyHit,bill,fresh,Hit,h,ne,I,wx,wy]

omit [Space U] in
theorem chargeCopies (inside : ∀ z, A z → W z.1) {σ : V → U → V}
    (legal : ∀ a, Legal G P L W (fun x => σ x a))
    (x y : V) (a b : U) :
    let R := useColumn G L W σ
    I (A (x,a))*(I (A (y,b))*(I ((linked G L σ).adj (x,a) (y,b)) - I (G.adj x y))) ≤
      contact G.adj (R x a) (cell A y b) + contact G.adj (R y b) (cell A x a) +
      contact (rowEdge G P L) (R x a) (R y b) := by
  intro R
  have nr (v : V) (u : U) (z : V) : 0 ≤ R v u z := nn _
  have nh (v : V) (u : U) (z : V) : 0 ≤ cell A v u z := nn _
  have n₁ := contactNonnegative G.adj (nr x a) (nh y b)
  have n₂ := contactNonnegative G.adj (nr y b) (nh x a)
  have n₃ := contactNonnegative (rowEdge G P L) (nr x a) (nr y b)
  by_cases hx : A (x,a)
  · by_cases hy : A (y,b)
    · have e (v : V) (u : U) (h : A (v,u)) : cell A v u = original W σ v u := by
        have k : W v := inside _ h
        funext z
        simp [cell,original,h,k]
      rw [pos hx,pos hy,Int.one_mul,Int.one_mul,linkedBill G L σ x y a b (inside _ hx)
        (inside _ hy),e x a hx,e y b hy]
      exact billPays legal x y a b
    · rw [neg hy,Int.zero_mul,Int.mul_zero]
      omega
  · rw [neg hx,Int.zero_mul]
    omega

theorem coVol (F : Graph (V × U)) (A : V × U → Prop) :
    vol F A = sum (fun x => sum (fun y => sum (fun a => sum (fun b =>
      I (A (x,a)) * (I (A (y,b)) * I (F.adj (x,a) (y,b))))))) := by
  unfold vol deg onS
  rw [sumPairs]
  apply eq
  intro x
  rw [swap]
  apply eq
  intro a
  dsimp only
  rw [sumPairs,←mul]
  apply eq
  intro y
  rw [←mul]

/-- Added volume in an arbitrary subset of the common copy graph.
The original endpoints are charged with their actual multiplicities.
Both replacement endpoints may still use their full column prices. -/
theorem copyPrice (inside : ∀ z, A z → W z.1) {σ : V → U → V}
    (legal : ∀ a, Legal G P L W (fun x => σ x a))
    {m : V → Int} (loads : ∀ z, totals (useColumn G L W σ) z ≤ m z) :
    vol (linked G L σ) A - vol (pull G Prod.fst) A ≤
      2*contact G.adj m (wt A)+contact (rowEdge G P L) m m := by
  let R := useColumn G L W σ
  have bd : vol (linked G L σ) A - vol (pull G Prod.fst) A ≤
      sum (fun x => sum (fun y => sum (fun a => sum (fun b =>
        contact G.adj (R x a) (cell A y b) + contact G.adj (R y b) (cell A x a) +
        contact (rowEdge G P L) (R x a) (R y b))))) := by
    rw [coVol,coVol]
    simp only [←sub,←Int.mul_sub]
    exact mono fun x => mono fun y => mono fun a => mono fun b =>
      chargeCopies inside legal x y a b
  simp only [add] at bd
  rw [aggregate G.adj R (cell A),aggregateFlip G.adj R (cell A),
    aggregate (rowEdge G P L) R R,cellTotal] at bd
  have nb : ∀ z, 0 ≤ wt A z := fun _ => sz _
  have na : ∀ z, 0 ≤ totals R z := actualLoad G L W σ
  have t₁ := contactMono G.adj na nb loads (fun z => Int.le_refl (wt A z))
  have t₂ := contactMono (rowEdge G P L) na na loads loads
  omega

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.copyPrice
