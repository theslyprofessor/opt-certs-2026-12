/- Derived from FlowCorners.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowDone
import LowTry1760FlexRates
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6500000
set_option maxRecDepth 60000

variable {J : Type} [Space J] {D E y d extra : Rat}
variable {H T S : J → Prop} {π M m X u : J → Rat}
variable {N : J → J → Rat}

def shortAt (X u : J → Rat) (k i : J) := cornerMass (X i) (u i) i k

/-- The common corner distribution lives on H. The actual origin
collection T may include specials S and omit exempt heavy labels.
Setting u i to zero keeps i fixed while interpolating the other lists. -/
structure FixedPool (H T S : J → Prop) (M π m X u : J → Rat) (D E : Rat) : Prop where
  mix : LossMixture H D E M π
  origins : ∀ i, T i → ¬S i → H i
  shift : ∀ i, T i → ¬S i → 0 ≤ u i
  room : ∀ i, T i → ¬S i → 0 < X i-u i
  covers : ∀ i, T i → ¬S i → X i-u i*π i ≤ m i

variable (b : FixedPool H T S M π m X u D E)
include b

theorem FixedPool.ordinary (pd : 0 ≤ d) {i j : J} (hi : T i) (hj : T j) :
    Priced H π (ordinaryAt S d m i j) (fun k => ordinaryAt S d (shortAt X u k) i j) := by
  by_cases e : i=j ∨ S i ∨ S j
  · simp only [ordinaryAt,if_pos e]
    exact b.mix.const 0
  have ni : ¬S i := by grind
  have nj : ¬S j := by grind
  simp only [ordinaryAt,if_neg e]
  have p := b.mix.flexTwo (b.origins i hi ni) (b.origins j hj nj)
    (show i≠j by grind) (b.shift i hi ni) (b.shift j hj nj)
    (b.room i hi ni) (b.room j hj nj) (b.covers i hi ni) (b.covers j hj nj)
  exact p.scale pd

theorem FixedPool.special (pd : 0 ≤ d) {i j : J} (hi : T i) (hj : T j) :
    Priced H π (specialAt S d m i j) (fun k => specialAt S d (shortAt X u k) i j) := by
  by_cases e : i=j
  · simp only [specialAt,if_pos e]
    exact b.mix.const 0
  by_cases ni : S i
  · by_cases nj : S j
    · simp only [specialAt,if_neg e,if_pos ni,if_pos nj]
      exact b.mix.const 0
    simp only [specialAt,if_neg e,if_pos ni,if_neg nj]
    have p := b.mix.flexOne (b.origins j hj nj) (b.shift j hj nj)
      (b.room j hj nj) (b.covers j hj nj)
    exact p.scale pd
  by_cases nj : S j
  · simp only [specialAt,if_neg e,if_neg ni,if_pos nj]
    have p := b.mix.flexOne (b.origins i hi ni) (b.shift i hi ni)
      (b.room i hi ni) (b.covers i hi ni)
    exact p.scale pd
  simp only [specialAt,if_neg e,if_neg ni,if_neg nj]
  exact b.mix.const 0

omit b in
theorem Priced.toll {c : J → J → Rat} {g : J → J → J → Rat}
    (nn : ∀ i j, T i → T j → 0 ≤ N i j)
    (h : ∀ i j, T i → T j → Priced H π (c i j) (fun k => g k i j)) :
    Priced H π (tollAt T N c) (fun k => tollAt T N (g k)) := by
  let half : Rat := 1/2
  have e : ∀ x : Rat, x/2 = half*x := by intro x; unfold half; grind
  unfold tollAt
  simp only [e]
  refine Priced.scale ?_ (show 0 ≤ half by unfold half; grind)
  apply Priced.total
  intro i hi
  apply Priced.total
  intro j hj
  simpa only [Rat.mul_comm (N i j)] using (h i j hi hj).scale (nn i j hi hj)

theorem FixedPool.finish (pd : 0 ≤ d) (py : 0 < y)
    (nn : ∀ i j, T i → T j → 0 ≤ N i j)
    (test : ∀ k, H k → scaledTerms T S (shortAt X u k) d y N + extra < d) :
    scaledTerms T S m d y N + extra < d := by
  have o := Priced.toll (c:=ordinaryAt S d m) (g:=fun k => ordinaryAt S d (shortAt X u k))
    nn (fun _ _ => b.ordinary pd)
  have p := Priced.toll (c:=specialAt S d m) (g:=fun k => specialAt S d (shortAt X u k))
    nn (fun _ _ => b.special pd)
  have q := b.mix.const ((d/sq y)*tollAt T N (pairAt S))
  have r := b.mix.const extra
  have inv : 0 ≤ 1/y := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr py)
  exact b.mix.finish (((o.add (p.scale inv)).add q).add r) test

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.FixedPool.finish
