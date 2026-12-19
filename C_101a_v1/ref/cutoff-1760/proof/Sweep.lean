import Slack
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {r : Int}

variable {V : Type} [Space V] {W U : V → Prop}

/-- At each step charge every deleted point its pivot's full degree in W.
The full degree stays fixed as the remaining set U shrinks. -/
theorem sweep (G : Graph V) (W : V → Prop) (r : Int) (hr : 1 ≤ r) (n : Nat) (U : V → Prop)
    (inside : ∀ x, U x → W x) (limit : size U ≤ n) :
    ∃ P, Free G U P ∧ Fits r (onS U (deg G W) + size P*r*r - 2*r*size U)
      (onS P (deg G W) - size U) := by
  induction n generalizing U with
  | zero =>
    have nu := sz U
    have z : ∀ x, ¬U x := by
      intro x p
      have t : I (U x) ≤ size U := single (fun i => nn (U i)) x
      rw [pos p] at t;omega
    refine ⟨U,⟨fun _ a => a,fun x _ a => False.elim (z x a)⟩,?_⟩
    have o : onS U (deg G W) = 0 := by simp [onS,I,z,const]
    rw [show size U=0 by omega,o]
    simp [Fits];omega
  | succ n ih =>
    by_cases b : size U ≤ n
    · exact ih _ inside b
    obtain ⟨p,hp,m⟩ := minOn (deg G W) (someP (show 0<size U by omega))
    let S := fun x => U x ∧ G.adj p x
    let T := fun x => U x ∧ ¬G.adj p x
    have c (x : V) : I (U x) = I (S x) + I (T x) := by
      by_cases h : G.adj p x <;> simp [I,S,T,h]
    have su := cutSize c
    have ps : S p := ⟨hp,G.refl p⟩
    have sm : I (S p) ≤ size S := single (fun i => nn (S i)) p
    rw [pos ps] at sm
    obtain ⟨A,w,l⟩ := ih T (fun x u => inside x u.1) (by omega)
    have sub : Free G U A := ⟨fun x a => (w.inside _ a).1, w.sep⟩
    have off (x : V) (a : A x) : ¬G.adj p x := (w.inside _ a).2
    have ap : ¬A p := fun a => off p a (G.refl p)
    refine ⟨_,enlarge sub hp off,?_⟩
    have d : size S ≤ deg G W p := by
      rw [degSize];exact sizeMono (fun y s => ⟨inside y s.1,s.2⟩)
    have charge : size S * deg G W p ≤ onS S (deg G W) := by
      rw [←onConst]; apply onMono;intro x z;exact m x z.1
    have u := (partFits (r:=r) (sz S) d charge).combine l
    rw [cut c,addPoint _ _ ap,cut (plusOne ap),onOne]
    have x : onS S (deg G W) + onS T (deg G W) + (size A+1)*r*r - 2*r*size U =
      onS S (deg G W)+r*r-2*r*size S + (onS T (deg G W) + size A*r*r - 2*r*size T) := by
      rw [su];grind
    rw [x,show onS A (deg G W) + deg G W p - size U =
      deg G W p - size S + (onS A (deg G W)-size T) by omega]
    exact u
end FixGraph.Front
