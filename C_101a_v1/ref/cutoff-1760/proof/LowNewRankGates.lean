/- Derived from RankGates.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankUse

/-! Five normalized thresholds suffice for every destination on a box.
    An ordered pair of competing destinations cannot contain the sender.
    This is what permits the two heavy senders' exceptional thresholds. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 4400000
set_option maxRecDepth 14000

structure Box where
  a : Rat
  b : Rat
  x : Rat
  y : Rat
  h : Rat
  E : Rat
  ε : Rat

structure Thresholds where
  light : Rat
  toD : Rat
  toY : Rat
  fromD : Rat
  fromY : Rat

def lightCheck (lo hi h E ε l t : Rat) : Prop :=
  let v := 1+lo-E-2*t
  let δ := 1-E-2*l
  0 ≤ v ∧ ε ≤ v*δ ∧ hi*h+ε ≤ v*(h+δ)

def cornerCheck (a b x y E ε d u : Rat) : Prop :=
  let δ := 1-E-2*d
  let γ := 1-E-2*u
  ε ≤ γ*a+δ*(x+γ) ∧ ε ≤ γ*a+δ*(y+γ) ∧
  ε ≤ γ*b+δ*(x+γ) ∧ ε ≤ γ*b+δ*(y+γ)

def gateCheck (B : Box) (t : Thresholds) : Prop :=
  let δ := 1-B.E-2*t.light
  0 ≤ δ ∧ B.ε ≤ δ*δ ∧ t.toD ≤ t.fromY ∧ t.toY ≤ t.fromD ∧
  lightCheck B.a B.b B.h B.E B.ε t.light t.fromY ∧
  lightCheck B.x B.y B.h B.E B.ε t.light t.fromD ∧
  cornerCheck B.a B.b B.x B.y B.E B.ε t.toD t.toY

instance (B : Box) (t : Thresholds) : Decidable (gateCheck B t) := by
  unfold gateCheck lightCheck cornerCheck; infer_instance

theorem twoLight {x y E ε l : Rat}
    (px : 0 ≤ x) (py : 0 ≤ y)
    (nn : 0 ≤ 1-E-2*l) (g : ε ≤ (1-E-2*l)*(1-E-2*l)) :
    x*y+ε ≤ (1+x-E-2*l)*(1+y-E-2*l) := by
  have := Rat.mul_nonneg nn px
  have := Rat.mul_nonneg nn py
  grind

theorem oneLight {a b h E ε t u l x y : Rat}
    (lo : a ≤ x) (hi : x ≤ b) (py : 0 ≤ y) (hy : y ≤ h)
    (nn : 0 ≤ 1-E-2*l) (ut : u ≤ t) (g : lightCheck a b h E ε l t) :
    x*y+ε ≤ (1+x-E-2*u)*(1+y-E-2*l) := by
  have v := markedThreshold py hy hi g.2.1 g.2.2
  have := Rat.mul_le_mul_of_nonneg_right
    (show 1+a-E-2*t ≤ 1+x-E-2*u by grind)
    (show 0 ≤ y+(1-E-2*l) by grind)
  grind

theorem twoHeavy {a b x y E ε d u D Y : Rat}
    (lo : a ≤ D) (hi : D ≤ b) (ly : x ≤ Y) (hy : Y ≤ y)
    (g : cornerCheck a b x y E ε d u) :
    D*Y+ε ≤ (1+D-E-2*d)*(1+Y-E-2*u) := by
  have v := dualThreshold (δ:=1-E-2*d) (γ:=1-E-2*u) lo hi ly hy
    g.1 g.2.1 g.2.2.1 g.2.2.2
  grind

variable {V : Type}

def chooseThresholds (t : Thresholds) (D Y i j : V) : Rat :=
  if j=D then (if i=Y then t.fromY else t.toD)
  else if j=Y then (if i=D then t.fromD else t.toY)
  else t.light

structure Fits (B : Box) (P : V → Prop) (D Y : V) (d : V → Rat) : Prop where
  fst : P D
  snd : P Y
  diff : D ≠ Y
  peak : B.a ≤ d D ∧ d D ≤ B.b
  next : B.x ≤ d Y ∧ d Y ≤ B.y
  rest : ∀ i, P i → i≠D → i≠Y → d i ≤ B.h

variable {D Y : V} {B : Box} {t : Thresholds} {P : V → Prop} {d : V → Rat}

theorem fitCap (f : Fits B P D Y d) (pos : ∀ i, P i → 0 ≤ d i)
    (ok : gateCheck B t) (i j : V) (pj : P j) :
    2*chooseThresholds t D Y i j ≤ 1+d j-B.E := by
  obtain ⟨p,_,q,r,A,C,_⟩ := ok
  have h := pos j pj
  have a := f.peak.1
  have b := f.next.1
  have u := A.1
  have v := C.1
  unfold chooseThresholds
  split
  · split <;> grind
  split
  · split <;> grind
  grind

theorem fitPair (f : Fits B P D Y d) (pos : ∀ i, P i → 0 ≤ d i)
    (ok : gateCheck B t)
    (i j : V) (pj : P j) (ji : j ≠ i) (k : V) (pk : P k) (ki : k ≠ i) (jk : j ≠ k) :
    d j*d k+B.ε ≤ (1+d j-B.E-2*chooseThresholds t D Y i j)*
      (1+d k-B.E-2*chooseThresholds t D Y i k) := by
  obtain ⟨p,s,q,r,A,C,H⟩ := ok
  have dj (u : V) : chooseThresholds t D Y u D ≤ t.fromY := by
    unfold chooseThresholds; rw [if_pos rfl]; split <;> grind
  have yj (u : V) : chooseThresholds t D Y u Y ≤ t.fromD := by
    unfold chooseThresholds
    rw [if_neg (Ne.symm f.diff),if_pos rfl]
    split <;> grind
  have l (x : V) (a : x≠D) (b : x≠Y) : chooseThresholds t D Y i x=t.light := by
    rw [chooseThresholds,if_neg a,if_neg b]
  have h (id : D≠i) (iy : Y≠i) :
      d D*d Y+B.ε ≤ (1+d D-B.E-2*chooseThresholds t D Y i D)*
        (1+d Y-B.E-2*chooseThresholds t D Y i Y) := by
    rw [chooseThresholds,chooseThresholds,if_pos rfl,if_neg (Ne.symm iy),
      if_neg (Ne.symm f.diff),if_pos rfl,if_neg (Ne.symm id)]
    exact twoHeavy f.peak.1 f.peak.2 f.next.1 f.next.2 H
  by_cases jd : j=D
  · subst j
    by_cases ky : k=Y
    · subst k
      exact h ji ki
    rw [l k (Ne.symm jk) ky]
    exact oneLight f.peak.1 f.peak.2 (pos k pk) (f.rest k pk (Ne.symm jk) ky) p (dj i) A
  by_cases jy : j=Y
  · subst j
    by_cases kd : k=D
    · subst k
      rw [Rat.mul_comm (d Y),Rat.mul_comm (1+d Y-B.E-_)]
      exact h ki ji
    rw [l k kd (Ne.symm jk)]
    exact oneLight f.next.1 f.next.2 (pos k pk) (f.rest k pk kd (Ne.symm jk)) p (yj i) C
  rw [l j jd jy,Rat.mul_comm (d j),Rat.mul_comm (1+d j-B.E-_)]
  by_cases kd : k=D
  · subst k
    exact oneLight f.peak.1 f.peak.2 (pos j pj) (f.rest j pj jd jy) p (dj i) A
  by_cases ky : k=Y
  · subst k
    exact oneLight f.next.1 f.next.2 (pos j pj) (f.rest j pj jd jy) p (yj i) C
  rw [l k kd ky]
  exact twoLight (pos k pk) (pos j pj) p s

variable [Space V] {G : Graph V} {r : Int} {e : Rat}

theorem boxGate (F : Frame G P r) (unit : e*((r-1:Int):Rat)=1)
    (pe : 0 < e) (ce : e ≤ B.E) (ce₂ : e+e*e ≤ B.ε)
    (f : Fits B P D Y (deficit G P r e)) (ok : gateCheck B t) :
    Gates G P r (rawThreshold (chooseThresholds t D Y) e) := by
  have nonnegative := fun i h => deficitPos F (i:=i) (Rat.le_of_lt pe) h
  exact calibratedGates F unit pe ce ce₂ _
    (fun i _ j pj _ => fitCap f nonnegative ok i j pj)
    (fun i _ j pj ji k pk ki jk => fitPair f nonnegative ok i j pj ji k pk ki jk)

end Private617.Rank
#print axioms Private617.Rank.boxGate
