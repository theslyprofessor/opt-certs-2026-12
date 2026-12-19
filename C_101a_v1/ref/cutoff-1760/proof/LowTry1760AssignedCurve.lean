/- Derived from AssignedCurve.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedLow
import LowTry1760AssignedInterpolation
import LowTry1760RemnantLines

/-! Interpolate along z first with the heavy cap at either extreme.
    Interpolate heavy credit w second with z fixed. No fictitious
    service floor is used at intermediate z or w. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

variable {s : Seven} {σ e U η D a z w high x y : Rat} {f : Rat → Rat}

def AssignedBoth (s : Seven) (σ e U η D a : Rat) (f : Rat → Rat) (z : Rat) :=
  let E := baseWidth σ e U η-σ
  AssignedPass s E (assignFloor σ e U η D) (z-a) (f z) ∧
    AssignedPass s E (lowPrice σ e η U D z) (z-a) 0

theorem fromHigh (low : y ≤ z) (up : z ≤ x) :
    ∃ k : Rat, 0 ≤ k ∧ k ≤ 1 ∧ mix k x y=z := by
  by_cases h : y=x
  · exact ⟨0,Rat.le_refl,by grind,by unfold mix; grind⟩
  obtain ⟨k,lo,hi,t⟩ := qInterp (show y < x by grind) low up
  exact ⟨1-k,by grind,by grind,by unfold mix at t ⊢; grind⟩

theorem AssignedBoth.across
    (p : AssignedBoth s σ e U η D a f high)
    (q : AssignedBoth s σ e U η D a f σ)
    (ep : 0 ≤ e) (peak : e < 2*σ) (limit : 2*σ-e ≤ 1)
    (pu : 0 ≤ U) (pn : 0 ≤ η) (over : UpLines f) (zero : f 0=0)
    (lower : σ ≤ z) (upper : z ≤ high) :
    AssignedBoth s σ e U η D a f z := by
  obtain ⟨k,lo,hi,kz⟩ := fromHigh lower upper
  have eq : mix k (high-a) (σ-a) ≤ z-a := by unfold mix at kz ⊢; grind
  have h0 : 0 ≤ f z := by rw [←zero]; exact over.mono Rat.le_refl (by grind)
  have lh : σ ≤ high := by grind
  have ua := over.convex (show 0 ≤ high by grind) (show 0 ≤ σ by grind) lo hi
  rw [kz] at ua
  have price := lowMix (σ:=σ) (D:=D) lo hi lh peak pu pn
  rw [kz] at price
  have top := lowTop σ e η U D high
  have base := lowSigma (U:=U) (D:=D) peak limit pn
  have cap := Rat.le_trans (lowTop σ e η U D z) p.1.high
  exact ⟨p.1.chord q.1 lo hi Rat.le_refl (flatLe _ _) p.1.high (by grind) eq h0 ua,
    p.2.chord q.2 lo hi (by rw [base]; exact top) price cap (by grind) eq Rat.le_refl
      (leFlat _ _)⟩

theorem AssignedBoth.credits
    (p : AssignedBoth s σ e U η D a f z)
    (ep : 0 ≤ e) (peak : e < 2*σ) (limit : 2*σ-e ≤ 1)
    (pu : 0 ≤ U) (pn : 0 ≤ η) (over : UpLines f) (zero : f 0=0)
    (lower : σ ≤ z) (nw : 0 ≤ w) (wz : w ≤ z) :
    AssignedPass s (baseWidth σ e U η-σ)
      (lowPrice σ e η U D (max σ w)) (z-a) (f (z-w)) := by
  have h0 : 0 ≤ f (z-w) := by rw [←zero]; exact over.mono Rat.le_refl (by grind)
  have base := lowSigma (U:=U) (D:=D) peak limit pn
  by_cases h : w ≤ σ
  · have eq : max σ w=σ := by rw [Rat.max_def]; split <;> grind
    rw [eq,base]
    have cost := over.mono (show 0 ≤ z-w by grind) (show z-w ≤ z by grind)
    exact p.1.chord p.1 (k:=0) Rat.le_refl (by grind) Rat.le_refl (flatLe _ _)
      p.1.high Rat.le_refl (flatLe _ _) h0 (Rat.le_trans cost (leFlat _ _))
  have sw : σ ≤ w := by grind
  rw [show max σ w=w by rw [Rat.max_def,if_pos sw]]
  obtain ⟨k,lo,hi,kw⟩ := fromHigh sw wz
  have price := lowMix (σ:=σ) (D:=D) lo hi lower peak pu pn
  rw [kw,base] at price
  have cap := Rat.le_trans (lowTop σ e η U D w) p.1.high
  have cost := over.convex Rat.le_refl (show 0 ≤ z-σ by grind) lo hi
  rw [zero,show mix k 0 (z-σ)=z-w by unfold mix at kw ⊢; grind] at cost
  have right := over.mono (show 0 ≤ z-σ by grind) (show z-σ ≤ z by grind)
  exact p.2.chord p.1 lo hi (lowTop σ e η U D z) price cap Rat.le_refl
    (flatLe _ _) h0 (Rat.le_trans cost (blendLe lo hi Rat.le_refl right))

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.AssignedBoth.across
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.AssignedBoth.credits
