/- Derived from FeeEnds.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
import LowTry1760RowTest
import LowTry1760MixPrice

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

private theorem sqLine {low high d : Rat} (x y : Rat) (l : low ≤ d) (h : d ≤ high) :
    (high-low)*sq (x+y*d) ≤ (high-d)*sq (x+y*low)+(d-low)*sq (x+y*high) := by
  have a := Rat.mul_nonneg (show 0≤high-d by grind) (show 0≤d-low by grind)
  have b := Rat.mul_nonneg (show 0≤high-low by grind) (qSquare y)
  have c := Rat.mul_nonneg a b
  unfold sq
  grind

private theorem maxPoint (a b : Rat) : max a b=a ∨ max a b=b := by
  change (if a≤b then b else a)=a ∨ (if a≤b then b else a)=b
  split <;> simp

private theorem peakLine {x d y : Rat} (l : x ≤ d) (h : d ≤ y)
    (F R : Rat → Rat)
    (f : (y-x)*F d ≤ (y-d)*F x+(d-x)*F y)
    (rx : F x ≤ R x) (ry : F y ≤ R y) (eqn : F d=R d) :
    R d ≤ max (R y) (R x) := by
  have m := maxBoth (R y) (R x)
  by_cases e : x=d
  · rw [←e]
    exact m.2
  have p := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans rx m.2) (show 0≤y-d by grind)
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ry m.1) (show 0≤d-x by grind)
  apply canR (show 0<y-x by grind)
  rw [eqn] at f
  grind

/-- A fixed light price and either branch of the error are quadratics
with nonnegative leading term. Endpoints suffice for every measured d. -/
theorem feeEnds {lo d hi e : Rat} (l : lo≤d) (h : d≤hi) (p : 0≤e)
    (v : Row) (M u k : Rat) :
    err v M e u k d ≤ max (err v M e u k hi) (err v M e u k lo) := by
  let c := (load v e 0 v.p0).c
  let z := fun a : Rat => M*c*(1+a-u)
  let r := fun a : Rat => e*(sq (k+z a)-k)
  have b : (hi-lo)*r d ≤ (hi-d)*r lo+(d-lo)*r hi := by
    have t := Rat.mul_le_mul_of_nonneg_left (sqLine (k+M*c*(1-u)) (M*c) l h) p
    unfold r z sq at *
    grind
  let H := fun a : Rat => max (sq a) (sq (a-v.a*z a))+r a
  change H d ≤ max (H hi) (H lo)
  rcases maxPoint (sq d) (sq (d-v.a*z d)) with g|g
  · have f : (hi-lo)*sq d ≤ (hi-d)*sq lo+(d-lo)*sq hi := by
      simpa only [Rat.one_mul,Rat.zero_add] using sqLine 0 1 l h
    have a (t : Rat) : sq t + r t ≤ H t := by
      have := (maxBoth (sq t) (sq (t-v.a*z t))).1
      unfold H
      grind
    exact peakLine l h (fun t => sq t+r t) H (by grind) (a lo) (a hi) (by unfold H; rw [g])
  · let F := fun t => sq (t-v.a*z t)
    have f : (hi-lo)*F d ≤ (hi-d)*F lo+(d-lo)*F hi := by
      have t := sqLine (-(v.a*M*c*(1-u))) (1-v.a*M*c) l h
      unfold F z sq at *
      grind
    have a (t : Rat) : F t + r t ≤ H t := by
      have := (maxBoth (sq t) (sq (t-v.a*z t))).2
      unfold H F
      grind
    exact peakLine l h (fun t => F t+r t) H (by grind) (a lo) (a hi) (by unfold H F; rw [g])

theorem affEnds {lo d hi e : Rat} (l : lo≤d) (h : d≤hi) (p : 0≤e)
    (M u k width c b : Rat) :
    affPoint M e u k width c b d ≤
    max (affPoint M e u k width c b hi) (affPoint M e u k width c b lo) := by
  let z := fun a : Rat => M*(c*(1+a-u)+b)
  let r := fun a : Rat => e*(sq (k+z a)-k)
  have b : (hi-lo)*r d ≤ (hi-d)*r lo+(d-lo)*r hi := by
    have t := Rat.mul_le_mul_of_nonneg_left (sqLine (k+M*(c*(1-u)+b)) (M*c) l h) p
    unfold r z sq at *
    grind
  let H := fun a : Rat => max (sq a) (sq (-a+width))+r a
  change H d ≤ max (H hi) (H lo)
  rcases maxPoint (sq d) (sq (-d+width)) with g|g
  · have f : (hi-lo)*sq d ≤ (hi-d)*sq lo+(d-lo)*sq hi := by
      simpa only [Rat.one_mul,Rat.zero_add] using sqLine 0 1 l h
    have a (t : Rat) : sq t + r t ≤ H t := by
      have := (maxBoth (sq t) (sq (-t+width))).1
      unfold H
      grind
    exact peakLine l h (fun t => sq t+r t) H (by grind) (a lo) (a hi) (by unfold H; rw [g])
  · let F := fun t => sq (-t+width)
    have f : (hi-lo)*F d ≤ (hi-d)*F lo+(d-lo)*F hi := by
      have t := sqLine width (-1) l h
      unfold F sq at *
      grind
    have a (t : Rat) : F t + r t ≤ H t := by
      have := (maxBoth (sq t) (sq (-t+width))).2
      unfold H F
      grind
    exact peakLine l h (fun t => F t+r t) H (by grind) (a lo) (a hi) (by unfold H F; rw [g])

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.feeEnds
