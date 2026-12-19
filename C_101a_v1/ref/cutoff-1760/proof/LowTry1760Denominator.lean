/- Derived from Denominator.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HeavyResidual
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 2400000
set_option maxRecDepth 60000

variable {V : Type}

private theorem clearOne (q : Rat) : (q.den:Rat)*q = (q.num:Rat) := by
  have d : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have p := Rat.natCast_pos.mpr d
  have e : (q.num:Rat)/(q.den:Rat)=q := by
    have b := Rat.num_divInt_den q
    rw [Rat.divInt_eq_div,Rat.intCast_natCast] at b
    exact b
  rw [Rat.mul_comm]
  have x : (q.num:Rat)/(q.den:Rat)*(q.den:Rat)=(q.num:Rat) :=
    Rat.div_mul_cancel (by grind)
  rwa [e] at x

private theorem clearList (w : V → Rat) (l : List V) :
    ∃ N : Nat, 0 < N ∧ ∀ i, i ∈ l → ∃ a : Int, (N:Rat)*w i=(a:Rat) := by
  induction l with
  | nil => exact ⟨1,by omega,by simp⟩
  | cons x l ih =>
    obtain ⟨n,p,f⟩ := ih
    refine ⟨n*(w x).den,Nat.mul_pos p (Nat.pos_of_ne_zero (w x).den_nz),?_⟩
    intro i h
    rcases List.mem_cons.mp h with eqn|inl
    · subst i
      refine ⟨(n:Int)*(w x).num,?_⟩
      rw [Rat.natCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.mul_assoc,clearOne]
    · obtain ⟨a,u⟩ := f i inl
      refine ⟨((w x).den:Int)*a,?_⟩
      rw [Rat.natCast_mul,Rat.intCast_mul,Rat.intCast_natCast,
        Rat.mul_comm (n:Rat),Rat.mul_assoc,u]

variable [Space V]

theorem clearRows (w : V → Rat) :
    ∃ (N : Nat) (m : V → Int), 0 < num (Fin N) ∧
       ∀ i, (num (Fin N):Rat)*w i=(m i:Rat) := by
  obtain ⟨n,p,c⟩ := clearList w Space.points
  have f := fun i => c i (Space.complete i)
  refine ⟨n,fun i => choose (f i),?_,?_⟩
  · rw [finNum]; omega
  · intro i
    rw [finNum,Rat.intCast_natCast]
    exact choose_spec (f i)

variable {P L W : V → Prop} {G : Graph V}

/-- Common denominators on all rows, no integrality assumption on the load itself. -/
theorem payRational (w : V → Rat) (lo : ∀ i, L i → 0 ≤ w i)
    {R : Rat} (pr : 0 < R)
    (pay : ∀ i x, L i → W x → G.adj x i →
      (size (through G P W i x):Rat)/R ≤
      (size (misses G (sole G P i) x):Rat)/R * w i) :
    ∃ (N : Nat) (m : V → Int), 0 < num (Fin N) ∧
       (∀ i, (num (Fin N):Rat)*w i=(m i:Rat)) ∧
       (∀ i, L i → 0 ≤ m i) ∧ PaidPrefixes G P L W (num (Fin N)) m := by
  obtain ⟨N,m,n,p⟩ := clearRows w
  have pN := Rat.intCast_nonneg.mpr (show 0 ≤ num (Fin N) by omega)
  refine ⟨N,m,n,p,?_,?_⟩
  · intro i li
    apply Rat.intCast_nonneg.mp
    rw [←p]
    exact Rat.mul_nonneg pN (lo i li)
  · intro i x li wx e
    have raw := Rat.mul_le_mul_of_nonneg_right (pay i x li wx e) (Rat.le_of_lt pr)
    have nz : R ≠ 0 := by grind
    rw [Rat.div_mul_cancel nz,Rat.mul_assoc,Rat.mul_comm (w i),
      ←Rat.mul_assoc,Rat.div_mul_cancel nz] at raw
    have cast := Rat.mul_le_mul_of_nonneg_left raw pN
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_mul,Rat.intCast_mul,←p]
    rw [Rat.mul_comm (size (misses G (sole G P i) x):Rat) (w i),
        ←Rat.mul_assoc] at cast
    rw [Rat.mul_comm (size (misses G (sole G P i) x):Rat)]
    exact cast

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.payRational
