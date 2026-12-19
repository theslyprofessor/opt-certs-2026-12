/- Derived from Portions.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MixPrice
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {V : Type}

theorem mulAff {F : (V → Rat) → Rat} (v : Rat) (a : SeparateAffine F) :
    SeparateAffine (fun w => v * F w) := by
  intro w i
  dsimp only
  rw [a w i]
  grind

theorem minusAff {F H : (V → Rat) → Rat} (a : SeparateAffine F) (b : SeparateAffine H) :
    SeparateAffine (fun w => F w - H w) := by
  intro w i
  dsimp only
  rw [a w i,b w i]
  grind

variable [Space V] {X W P L : V → Prop} {G : Graph V}
variable {r k : Int}

/-- Crossing and missing weights of arbitrarily chosen portions of the originals.
All weights lie in [0,1] in applications. -/
def pEdges (G : Graph V) (P L W : V → Prop) (w s : V → Rat) :=
  rows L (fun i => w i * rows W (fun x => s x*(deg G (sole G P i) x:Rat)))

def pDebt (G : Graph V) (W : V → Prop) (s : V → Rat) :=
  rows W (fun x => rows W (fun y => s x*s y*(I (¬G.adj x y):Rat)))

def pFee (G : Graph V) (P L W : V → Prop) (w : V → Rat) (c : Rat) (s : V → Rat) :=
  2*pEdges G P L W w s - pDebt G W s - c*rows W s

theorem affFee (G : Graph V) (P L W : V → Prop) (w : V → Rat) (c : Rat) :
    SeparateAffine (pFee G P L W w c) := by
  have e : SeparateAffine (pEdges G P L W w) := by
    apply sumAff (F:=fun i s => w i * rows W (fun x => s x*(deg G (sole G P i) x:Rat))) L
    intro i
    apply mulAff (F:=fun s => rows W (fun x => s x*(deg G (sole G P i) x:Rat)))
    exact sumAff (F:=fun x s => s x*(deg G (sole G P i) x:Rat)) W
      (fun x => linearAff _ _)
  have d : SeparateAffine (pDebt G W) := by
    apply sumAff (F:=fun x s => rows W (fun y => s x*s y*(I (¬G.adj x y):Rat))) W
    intro x
    apply sumAff (F:=fun y s => s x*s y*(I (¬G.adj x y):Rat)) W
    intro y
    exact bilinearAff x y _ (by rintro rfl; simp [I,G.refl])
  have m : SeparateAffine (rows W) := by
    apply sumAff (F:=fun i s => s i) W
    intro i
    simpa only [Rat.mul_one] using linearAff i 1
  exact minusAff (minusAff (mulAff 2 e) d) (mulAff c m)

theorem pSize {s : V → Rat} (sub : ∀ x, X x → W x)
    (atW : ∀ x, W x → s x=(I (X x):Rat)) : rows W s = (size X:Rat) := by
  have y : rows W s = rows X (fun _ => 1) := by
    rw [qRestrict sub]
    exact qEq fun x h => by rw [atW x h,Rat.mul_one]
  rw [y,qConst,Rat.mul_one]

theorem pEdgesExact {s : V → Rat} (sub : ∀ x, X x → W x)
    (atW : ∀ x, W x → s x=(I (X x):Rat)) (G : Graph V) (P L : V → Prop) (w : V → Rat) :
    pEdges G P L W w s = adjPart G P L X w := by
  apply qEq
  intro i _
  rw [gRow,cross,←qCast,qRestrict sub]
  have eqn : rows W (fun x => s x*(deg G (sole G P i) x:Rat)) =
      rows W (fun x => (I (X x):Rat)*(deg G (sole G P i) x:Rat)) :=
    qEq fun x h => by rw [atW x h]
  rw [eqn]

theorem pDebtExact {s : V → Rat} (sub : ∀ x, X x → W x)
    (atW : ∀ x, W x → s x=(I (X x):Rat)) (G : Graph V) :
    pDebt G W s = (debt G X:Rat) := by
  rw [debtSum,←qCast,qRestrict sub]
  apply qEq
  intro x hx
  have f : size (misses G X x) = onS X (fun y => I (¬G.adj x y)) := by
    exact (onI X (fun y => ¬G.adj x y)).symm
  rw [f,←qCast,qRestrict sub,←qMul]
  apply qEq
  intro y hy
  rw [atW x hx,atW y hy,Rat.mul_assoc]

/-- Interpolate over arbitrary original-vertex portions. The size square
must be combined with the original volume *before* taking any corner. -/
theorem portions (frame : Frame G P r) (tangent : Tangents G r)
    (heavy : HasHeavy G P L W) (subL : ∀ i, L i → P i)
    (hk : 2 ≤ k) (enough : k+size L ≤ r)
    (w : V → Rat) (bounds : ∀ i, L i → 0 ≤ w i ∧ w i ≤ 1)
    (s : V → Rat) (part : ∀ x, W x → 0 ≤ s x ∧ s x ≤ 1) :
    let m := rows W s
    let D := deficit G P L r w
    let T := rows L w
    2*pEdges G P L W w s + pairPart G P L w ≤
      pDebt G W s + (2*(r:Rat)-2*((k:Rat)*(r:Rat)+D))*m +
      ((k:Rat)*(r:Rat)+D)*((k:Rat)*(r:Rat)+D)-(k:Rat)*(r:Rat)*(r:Rat) +
      (r:Rat)*(((k:Rat)+T)*((k:Rat)+T)-(k:Rat)) := by
  let c := 2*(r:Rat)-2*((k:Rat)*(r:Rat)+deficit G P L r w)
  obtain ⟨t,ll,ht⟩ := corners (affFee G P L W w c) s part
  let X := fun x => W x ∧ t x=1
  have sub : ∀ x, X x → W x := fun _ p => p.1
  have atW (x : V) (wx : W x) : t x=(I (X x):Rat) := by
    rcases ht x wx with e|e <;> simp [I,X,wx,e]
  have g := mixed frame tangent (W:=X) (fun x ex => heavy x (sub x ex)) subL
    hk enough w bounds
  rw [pFee,pFee,pEdgesExact sub atW,pDebtExact sub atW,pSize sub atW] at ll
  unfold c at ll
  dsimp only at g ⊢
  unfold debt at ll
  unfold beta at g
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at g ll
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.portions
