/- Derived from SlotPair.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PairFlow
import LowTry1760PriceReal
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Inversion Replacement
set_option maxHeartbeats 6200000
set_option maxRecDepth 65000
variable {V : Type} [Space V] {G : Graph V}
variable {X P L W T S Q : V → Prop} {H : V → V → Prop}
variable {ρ e U D d η σ : Rat} {s : V → Rat}

/-- Retain the second epsilon in the two-row bound. It is lost if we
first interpolate to the deliberately weakened corner width D. -/
theorem Served.twoRoom (v : Served W s ρ (D+d)) (p : 0 ≤ ρ) (t : IsSplit W T H)
    (sub : ∀ i, S i → T i)
    (h : Pool T (drift H ρ) (unpaid G H ρ) (surplus G H ρ) ρ U d)
    (pa : 0 < 2*σ-e) (cut : 2*σ-e ≤ 1-ρ)
    (hn : 0 ≤ η) (b : -η ≤ d)
    (initial : ∀ i, S i → 1-2*σ-e-erode (drift H ρ) (surplus G H ρ) (2*σ-e) i ≤
      (size (allowedSet G X H i):Rat)*ρ) :
    let N := available G X H s ρ
    ∀ i j, S i → S j → i≠j → pairD σ e U η D + (1-2*σ) ≤ N i+N j := by
  intro N i j si sj ne
  let c := fun y => erode (drift H ρ) (surplus G H ρ) (2*σ-e) y + lossAt H s ρ y
  have charge (y : V) (sy : S y) : 0 ≤ c y := by
    have r := h.erodeNN pa cut (sub y sy)
    have q := v.part p t (sub y sy)
    unfold c
    grind
  have mass (y : V) (sy : S y) : 1-2*σ-e-c y ≤ N y := by
    have q := v.width p t (sub y sy) G X
    have u := initial y sy
    unfold c N
    grind
  have cost : rows S c ≤ 2*((U+η)/(2*σ-e))-2*η+D :=
    h.lossAll pa cut p hn b sub (lossAt H s ρ) (v.subset p t sub)
  have z := Rat.le_trans (poolTwo charge si sj ne) cost
  have l := mass i si
  have r := mass j sj
  unfold pairD
  grind

variable {n i prev : Nat} {B u : Rat} {v : Row} {k : V → Int}
variable {l : V → Rat} {A : V → V → Prop} {F : V → V → Rat}
variable {x y j : V}

theorem Pressure.requiredSome (a : Pressure G P L W A H n prev i B u v k l F)
    (need : Needed G P L X Q (n:Int)) : ∃ b, required P L Q b := by
  obtain ⟨_,_,_,_,nn,_⟩ := rowEndpoints v a.stop.row a.stop.checked
  apply Classical.byContradiction
  intro fail
  have q : size Q ≤ size L := by
    apply sizeMono
    intro b qb
    apply Classical.byContradiction
    intro e
    exact fail ⟨b,⟨need.labels b qb,e⟩,qb⟩
  have h := a.stop.count
  have s := need.sizeX
  have z := need.total
  omega

/-- Both alternatives of the pair checker apply to one matrix.
The direct branch uses E, the weighted branch uses E-e. -/
theorem Pressure.pairBoth (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (frame : Frame G P (n:Int))
    (need : Needed G P L (fun w => w=x ∨ w=y) Q (n:Int))
    (pj : P j) (hx : primary G P L A H j x) (hy : primary G P L A H j y)
    (bad : collected P F x + collected P F y < v.s) (o : ∀ t, Q t → t≠j) :
    let K := ((v.n+i:Nat):Int)
    let ρ := (n:Rat)⁻¹
    let N := available G (fun w => w=x ∨ w=y) H s ρ
    let δ := doubleMinimum v B u K
    let E := 1-2*v.s
    let T := required P L Q
    Served W s ρ (doubleCost v B u K + widthDelta W n K) →
    (∃ π, LossMixture T δ (E-1/1760) N π) ∧
      (∀ t t', T t → T t' → t≠t' → δ+E ≤ N t+N t') := by
  intro K ρ N δ E T served
  obtain ⟨b,rb⟩ := a.requiredSome need
  refine ⟨a.pairEstimate hr frame pj hx hy bad o rb served,?_⟩
  have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < n by omega)))
  have cut := invAt1760 hr
  have g : LightGuard v (1/1760) := by
    simpa only [Rat.natCast_ofNat] using lightGuard a.stop.row
  have u1 := g.sigma
  have u2 := g.top
  have q := a.roomPos hr frame
  exact served.twoRoom p a.opt.split (S:=T) (fun _ h => h.1) a.balance
    (σ:=v.s) (e:=1/1760) (by grind) (by grind) q.2.1 q.2.2.1
    (X:=fun w => w=x ∨ w=y)
    (fun _ h => a.ledger.twoWidths a.parts pj hx hy bad p o h)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.pairBoth
