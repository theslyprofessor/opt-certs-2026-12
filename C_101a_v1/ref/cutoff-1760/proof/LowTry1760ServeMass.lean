/- Derived from ServeMass.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Fallback
import LowTry1760HeavyPool
import LowTry1760SimplexLists

/-! Pass from a common service loss to the list masses used by sampling. -/
noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4200000

variable {V : Type} [Space V] {G : Graph V} {T S W X : V → Prop} {H : V → V → Prop}
variable {ρ σ e U d D η : Rat} {s : V → Rat}

def lossAt (H : V → V → Prop) (s : V → Rat) (ρ : Rat) (i : V) :=
  rows (H i) (fun x => 1-s x) * ρ

def allowedSet (G : Graph V) (X : V → Prop) (H : V → V → Prop) (i x : V) :=
  H i x ∧ ∀ y, X y → ¬ G.adj y x

def available (G : Graph V) (X : V → Prop) (H : V → V → Prop) (s : V → Rat)
    (ρ : Rat) (i : V) := rows (allowedSet G X H i) s * ρ

structure Served (W : V → Prop) (s : V → Rat) (ρ Δ : Rat) : Prop where
  bounds : ∀ x, W x → 0 ≤ s x ∧ s x ≤ 1
  cost : rows W (fun x => 1-s x) * ρ ≤ Δ

variable {Δ : Rat}

theorem Served.part (v : Served W s ρ Δ) (p : 0 ≤ ρ) (t : IsSplit W T H)
    {i : V} (ti : T i) : 0 ≤ lossAt H s ρ i := by
  apply Rat.mul_nonneg _ p
  exact qNonneg fun x a => by have := (v.bounds x (t.inside ti a)).2; grind

theorem Served.subset (v : Served W s ρ Δ) (p : 0 ≤ ρ) (t : IsSplit W T H)
    (sub : ∀ i, S i → T i) : rows S (lossAt H s ρ) ≤ Δ := by
  have u := v.cost
  rw [splitRows t] at u
  apply Rat.le_trans (partOfPool (fun _ a => v.part p t a) sub)
  unfold lossAt
  rw [qRight]
  exact u

theorem Served.localLoss (v : Served W s ρ Δ) (p : 0 ≤ ρ) (t : IsSplit W T H)
    {i : V} (ti : T i) : lossAt H s ρ i ≤ Δ :=
  Rat.le_trans (pointPool (f:=lossAt H s ρ) (T:=T) (fun _ a => v.part p t a) ti) (v.subset (S:=T) p t (fun _ a => a))

theorem Served.width (v : Served W s ρ Δ) (p : 0 ≤ ρ) (t : IsSplit W T H)
    {i : V} (ti : T i) (G : Graph V) (X : V → Prop) :
    (size (allowedSet G X H i):Rat)*ρ-lossAt H s ρ i ≤ available G X H s ρ i := by
  have g (x : V) (a : H i x) : 0 ≤ 1-s x := by
    have u := (v.bounds x (t.inside ti a)).2
    grind
  have u := partOfPool g (S:=allowedSet G X H i) (fun _ a => a.1)
  rw [qSub,qConst,Rat.mul_one] at u
  have b := Rat.mul_le_mul_of_nonneg_right u p
  unfold lossAt available
  grind

omit [Space V] in
theorem allowedOne (G : Graph V) (H : V → V → Prop) (i x : V) :
    allowedSet G (fun y => y=x) H i = misses G (H i) x := by
  funext v
  apply propext
  simp [allowedSet,misses]

omit [Space V] in
theorem allowedTwo (G : Graph V) (H : V → V → Prop) (i x y : V) :
    allowedSet G (fun w => w=x ∨ w=y) H i =
      (fun w => misses G (H i) x w ∧ misses G (H i) y w) := by
  funext v
  apply propext
  simp only [allowedSet,misses]
  grind

def pairD (σ e U η D : Rat) :=
  1-2*σ-2*((U+η)/(2*σ-e)+e)+η-D+η

theorem Served.simplex (v : Served W s ρ (D+d)) (p : 0 ≤ ρ) (t : IsSplit W T H)
    (sub : ∀ i, S i → T i)
    (h : Pool T (drift H ρ) (unpaid G H ρ) (surplus G H ρ) ρ U d)
    (pa : 0 < 2*σ-e) (cut : 2*σ-e ≤ 1-ρ)
    (ep : 0 ≤ e) (hn : 0 ≤ η) (b : -η ≤ d)
    (pd : 0 < pairD σ e U η D)
    (initial : ∀ i, S i → 1-2*σ-e-erode (drift H ρ) (surplus G H ρ) (2*σ-e) i ≤
      (size (allowedSet G X H i):Rat)*ρ) {j : V} (a : S j) :
    ∃ π, LossMixture S (pairD σ e U η D) (1-2*σ-e) (available G X H s ρ) π := by
  have cost := h.lossAll pa cut p hn b sub (lossAt H s ρ) (v.subset p t sub)
  refine makeMixture (s:=fun i => erode (drift H ρ) (surplus G H ρ) (2*σ-e) i +
        lossAt H s ρ i) a pd ?_ ?_ ?_
  · intro i si
    have r := h.erodeNN pa cut (sub i si)
    have q := v.part p t (sub i si)
    grind
  · unfold pairD
    grind
  intro i si
  have q := v.width p t (sub i si) G X
  have u := initial i si
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Served.simplex
