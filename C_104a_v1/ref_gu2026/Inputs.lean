import OneThird.Basic

/-!
# Results used as hypotheses

These are the statements from the literature that rest on continuous convex-geometric or
correlation inequalities (Kahn–Saks via Aleksandrov–Fenchel, Prékopa, FKG, Brunn–Minkowski,
Fishburn).  The main theorem is proved from them; everything else is proved in Lean.

* `KahnSaks`: Kahn–Saks, *Balancing poset extensions*, Order 1 (1984), Theorem 2.5
  (as Bai–Chan Theorem 6.4).
* `BCBoundary`: `p (b₂ - b₁) ≤ b₁²`, from the proof of Bai–Chan Lemma 6.5 (log-concavity of
  the distribution function of `Z_y - Z_x` by Prékopa's theorem).
* `BC63`: Bai–Chan Lemma 6.3, `w_x ≤ μ_x`.
* `BC81`: Bai–Chan Lemma 8.1 (Haqi, Lemma 4.4, a consequence of Fishburn's inequality).
* `BC122`: Bai–Chan Lemma 12.2 (first and third inequalities of (12.1)).
* `BC123`: Bai–Chan Lemma 12.3.
* `BC152`: Bai–Chan Lemma 15.2 (first assertion).
-/

open Finset

namespace OneThird

open scoped Classical

/-- Kahn–Saks: for distinct `x, y` with `y ⊀ x`, the counts `N_j` of extensions with
`f(y) - f(x) = j` satisfy `N_j² ≥ N_{j-1} N_{j+1}` for `j ≥ 2`. -/
def KahnSaks : Prop :=
  ∀ {α : Type} [DecidableEq α] (P : FP α) (x y : α), x ∈ P.S → y ∈ P.S → x ≠ y → ¬ P.lt y x →
    ∀ j : ℤ, 2 ≤ j →
      (P.cnt (fun l => dif x y l = j - 1) : ℝ) * P.cnt (fun l => dif x y l = j + 1) ≤
        (P.cnt (fun l => dif x y l = j) : ℝ) ^ 2

/-- For incomparable `x, y` with `D = f(y) - f(x)`, `p = Pr(D < 0)`, `b_j = Pr(D = j)`:
`p (b₂ - b₁) ≤ b₁²`. -/
def BCBoundary : Prop :=
  ∀ {α : Type} [DecidableEq α] (P : FP α) (x y : α), P.Incomp x y →
    P.Pr (fun l => dif x y l < 0) *
        (P.Pr (fun l => dif x y l = 2) - P.Pr (fun l => dif x y l = 1)) ≤
      P.Pr (fun l => dif x y l = 1) ^ 2

/-- `w_x ≤ μ_x = 1/p_x`. -/
def BC63 : Prop :=
  ∀ {α : Type} [DecidableEq α] (P : FP α) (a : α), a ∈ P.S → P.w a * P.pf a ≤ 1

/-- Deleting a maximal element `c` of an ideal `J` does not lower the probability that a
uniform extension of the ideal ends in a given set `T ⊆ J \ {c}`. -/
def BC81 : Prop :=
  ∀ {α : Type} [DecidableEq α] (P : FP α) (J T : Finset α) (c : α),
    P.IsIdeal J → c ∈ J → (∀ z ∈ J, ¬ P.lt c z) → T ⊆ J.erase c →
      P.rho J T ≤ P.rho (J.erase c) T

/-- Insertion after an ideal: with `D` an ideal, `u ≠ v` outside `D`, condition on
`T_D < f(u), f(v)`; put `N = f(u) - T_D`, `L = f(v) - T_D`, `b₀ = Pr(L = 1 | C)`.  Then
`b₀ E[min(N,L) | C] ≤ Pr(L < N | C)` and `E[1 - (1+b₀)^{-N} | C] ≤ Pr(L < N | C)`
(written here after multiplying by `Pr(C)`). -/
def BC122 : Prop :=
  ∀ {α : Type} [DecidableEq α] (P : FP α) (Dset : Finset α) (u v : α),
    P.IsIdeal Dset → u ∈ P.S → v ∈ P.S → u ∉ Dset → v ∉ Dset → u ≠ v →
    0 < P.Pr (fun l => Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v) →
    (P.Pr (fun l => (Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v) ∧
          rk l v = Dset.sup (rk l) + 1) /
        P.Pr (fun l => Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v)) *
        P.Ex (fun l => if Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v then
            ((min (rk l u) (rk l v) : ℕ) : ℝ) - Dset.sup (rk l) else 0) ≤
      P.Pr (fun l => (Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v) ∧ rk l v < rk l u) ∧
    P.Ex (fun l => if Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v then
          1 - (1 + P.Pr (fun l => (Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v) ∧
                  rk l v = Dset.sup (rk l) + 1) /
                P.Pr (fun l => Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v)) ^
              (-(((rk l u : ℝ) - Dset.sup (rk l))))
        else 0) ≤
      P.Pr (fun l => (Dset.sup (rk l) < rk l u ∧ Dset.sup (rk l) < rk l v) ∧ rk l v < rk l u)

/-- Conditional first slot: for a family `A` closed under supersets, conditionally on the set of
elements before `y` lying in `A`, the probability that `y` sits in the first legal slot with
this property is at least `p_y`. -/
def BC123 : Prop :=
  ∀ {α : Type} [DecidableEq α] (P : FP α) (y : α) (A : Finset α → Prop),
    y ∈ P.S → (∀ B B', B ⊆ B' → A B → A B') →
    P.pf y * P.Pr (fun l => A (l.takeWhile (· ≠ y)).toFinset) ≤
      P.Pr (fun l => A (l.takeWhile (· ≠ y)).toFinset ∧
        ∀ z, (∃ i : ℕ, l[i]? = some z ∧ l[i + 1]? = some y) →
          (P.lt z y ∨ ¬ A (((l.takeWhile (· ≠ y)).toFinset).erase z)))

/-- Deleting an ideal: if `J ⊆ K` are ideals and `i` is available after both, then
`π_i(J) ≤ π_i(K) ≤ (1 + |K \ J|) π_i(J)`. -/
def BC152 : Prop :=
  ∀ {α : Type} [DecidableEq α] (P : FP α) (J K : Finset α) (i : α),
    P.IsIdeal J → P.IsIdeal K → J ⊆ K → i ∈ P.S → i ∉ K → P.below i ⊆ J →
      P.pi i J ≤ P.pi i K ∧ P.pi i K ≤ (1 + (K \ J).card) * P.pi i J

/-- All inputs together. -/
structure Inputs : Prop where
  ks : KahnSaks
  bnd : BCBoundary
  bc63 : BC63
  bc81 : BC81
  bc122 : BC122
  bc123 : BC123
  bc152 : BC152

end OneThird
