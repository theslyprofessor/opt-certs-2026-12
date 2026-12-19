/- Derived from PickRow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Promote
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

open Private617

def stoppedBlock (G : Graph V) (P : V → Prop) (r R : Nat) (s : List (List Row)) :=
  ∃ block v i u L prev A, block ∈ s ∧ v ∈ block ∧
    Stop G P r R prev A v i u L ∧
    (onS L (fun x => (r:Int)-size (sole G P x)):Rat) / (r:Rat) < A ∧
    ∀ x, L x → (((r:Int)-size (sole G P x):Int):Rat)/(r:Rat) ≤ v.a

private theorem castMono {a b : Int} (h : a ≤ b) {r : Nat} (p : 0 < r) :
    (a:Rat)/(r:Rat) ≤ (b:Rat)/(r:Rat) := by
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr p)))

/-- From a numerical hit, produce a row with an actual partition of pivots. -/
theorem pickRow {r R : Nat} {s : List (List Row)} {b : Nat → Int}
    (h : Frame G P (r:Int)) (hr : 1 ≤ r) (r0 : R ≤ r)
    (u : Ranking P (fun i => (r:Int) - size (sole G P i)) r b)
    (hit : Applies R (rawTail r b) (rawRow r b) s) :
    stoppedBlock G P r R s := by
  obtain ⟨prev,A,v,rs,mem,tail,price,sched⟩ := hit
  have t := sched
  rw [scheduleOK] at t
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  have low : v.n+0 < R := t.1.1.1.2.2.2.2.2
  obtain ⟨Q,q0,step,info⟩ := u.trace
  have subQ : ∀ n, n≤r → ∀ x, Q n x → P x := by
    intro n
    induction n with
    | zero => rw [q0];intros;assumption
    | succ n ih =>
      intro e x p
      obtain ⟨_,_,_,_,z⟩ := step n (by omega)
      rw [z] at p
      exact ih (by omega) x p.1
  have szQ := info v.n (by omega)
  have paid : (0:Rat)*(r:Rat) ≤ (size (held G P (Q v.n)):Rat) := by
    rw [Rat.zero_mul]
    exact Rat.intCast_nonneg.mpr (sz _)
  obtain ⟨w,j,z,T,m,_,a,subT,stop⟩ :=
    promoted h (subQ v.n (by omega)) szQ.1 paid (by omega) sched
  refine ⟨v::rs,w,j,z,T,prev,A,mem,m,stop,?_,?_⟩
  · let f := fun x => (r:Int)-size (sole G P x)
    have z1 : onS T f ≤ onS (Q v.n) f := by
      apply mono;intro x
      have pos : 0 ≤ f x ∨ ¬Q v.n x := by
        by_cases q : Q v.n x
        · exact Or.inl (Int.sub_nonneg_of_le (h.limit x (subQ v.n (by omega) x q)))
        · exact Or.inr q
      by_cases p : T x
      · rw [FixGraph.pos p,FixGraph.pos (subT _ p)]
        exact Int.le_refl _
      rw [neg p,Int.zero_mul]
      rcases pos with u|u
      · exact Int.mul_nonneg (nn _) u
      rw [neg u,Int.zero_mul]
      exact Int.le_refl _
    have z2 : onS (Q v.n) f = rawSum b r - rawSum b v.n := by
      have s : rawSum b v.n + onS (Q v.n) f = rawSum b r := szQ.2.trans u.total.symm
      omega
    rw [z2] at z1
    have p := castMono z1 hr
    unfold rawTail at tail
    change (onS T f:Rat)/(r:Rat) < A
    grind
  intro x a'
  obtain ⟨_,_,top,val,_⟩ := step v.n (by omega)
  have bx := top x (subT x a')
  rw [←val] at bx
  rw [a]
  exact Rat.le_trans (castMono bx hr) price
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.pickRow
