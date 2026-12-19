/- Derived from Erdos617.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Uniform

/- Independent statement check. Finite vertex sets are represented by
duplicate-free lists. Palette size counts labels seen on increasing pairs. -/
open Classical
noncomputable section
namespace Check101a

abbrev V (r : Nat) := Fin (r^2+1)
abbrev Edge (r : Nat) := {p : V r × V r // p.1 < p.2}

def property (r : Nat) : Prop :=
  ∀ color : Edge r → Fin r, ∃ S : List (V r),
    S.Nodup ∧ S.length = r+1 ∧
      ((List.finRange r).filter fun j =>
        decide (∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, color ⟨(x,y),h⟩ = j)).length ≤ r-1

def good (R : Nat) := 3 ≤ R ∧ ∀ r : Nat, R ≤ r → property r

private theorem transfer {r : Nat} (hr : 1760 ≤ r) : property r := by
  intro color
  let c (x y : V r) : Fin r :=
    if h : x < y then color ⟨(x,y),h⟩
    else if h' : y < x then color ⟨(y,x),h'⟩ else ⟨0, by omega⟩
  have eq (x y : V r) (ne : x ≠ y) : c x y = c y x := by
    have n : x.val ≠ y.val := fun hh => ne (Fin.ext hh)
    by_cases h : x < y
    · have hval : x.val < y.val := h
      have no : ¬ y < x := fun hrev => (Nat.not_lt_of_ge (Nat.le_of_lt hval)) hrev
      simp only [c, dif_pos h, dif_neg no]
    have nv : ¬ x.val < y.val := h
    have h' : y < x := (show y.val < x.val by omega)
    simp only [c, dif_neg h, dif_pos h']
  obtain ⟨j,S,nodup,sz,miss⟩ := Proof1760.uniform r hr c eq
  refine ⟨S,nodup,sz,?_⟩
  let present (k : Fin r) := decide (∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, color ⟨(x,y),h⟩ = k)
  have drop : ((List.finRange r).filter present).length < (List.finRange r).length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨j, List.mem_finRange j, ?_⟩
    intro hj
    obtain ⟨x,hx,y,hy,h,hit⟩ := of_decide_eq_true hj
    have bad := miss x hx y hy (by omega)
    rw [show c x y = color ⟨(x,y),h⟩ from dif_pos h] at bad
    exact bad hit
  rw [List.length_finRange] at drop
  change ((List.finRange r).filter present).length ≤ r-1
  omega

private theorem least (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m, P m ∧ (∀ k, P k → m ≤ k) ∧ m ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,hk⟩ := smaller
      obtain ⟨m,hm,b,l⟩ := ih k lt hk
      exact ⟨m,hm,b,Nat.le_trans l (Nat.le_of_lt lt)⟩
    exact ⟨n,h,fun k hk => Nat.le_of_not_gt (fun lt => smaller ⟨k,lt,hk⟩), Nat.le_refl _⟩

theorem cutoff : ∃ m, good m ∧ (∀ k, good k → m ≤ k) ∧ m ≤ 1760 :=
  least good 1760 ⟨by decide, fun _ hr => transfer hr⟩

set_option pp.fullNames true in
#print axioms cutoff
end Check101a
