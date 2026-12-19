/- Derived from Chain.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewArithmetic
namespace Private617
set_option maxHeartbeats 1000000

/-- T i is the remaining mass after i rows in decreasing order.
    d i is the (i+1)-st row. Finite sequences extend by zeros. -/
structure Profile (T d : Nat → Rat) : Prop where
  nn : ∀ i, 0 ≤ T i
  first : T 0 < 1
  split : ∀ i, T (i+1) + d i = T i
  desc : ∀ i j, i ≤ j → d j ≤ d i
  pos : ∀ i, 0 ≤ d i

theorem tail_step {T d : Nat → Rat} (h : Profile T d) (p n t : Nat)
    (a : Rat) (hp : p ≤ t) (ht : t ≤ n+1) (ha : a ≤ d n) :
    T t + a * ((t-p : Nat) : Rat) ≤ T p := by
  induction t with
  | zero =>
    have he : p = 0 := by omega
    simp [he] <;> grind
  | succ t ih =>
    by_cases b : t < p
    · have he : p = t+1 := by omega
      simp [he] <;> grind
    have k := ih (by omega) (by omega)
    have eq := h.split t
    have le := h.desc t n (by omega)
    have z : t+1-p = t-p+1 := by omega
    rw [z, Rat.natCast_add]
    grind

theorem indices (R prev : Nat) (tail : Rat) (r : Row) (rs : List Row)
    (ok : scheduleOK R prev tail r 0 0 (r::rs) = true) :
    prev ≤ r.n ∧ r.keep = r.n ∨ prev ≤ r.n ∧ r.keep = r.n+1 := by
  rw [scheduleOK] at ok
  simp only [Bool.and_eq_true] at ok
  have h := ok.1.1.2
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,le,alt,_⟩ := h.1.1.1.1
  exact alt.elim (fun e => Or.inl ⟨le,e⟩) (fun e => Or.inr ⟨le,e⟩)

/-- An actual rank block must apply. This does not prove the graph
    consequence of any one applicable block. -/
theorem hit {T d : Nat → Rat} (h : Profile T d) (R : Nat) (prev : Nat)
    (tail : Rat) (s : List (List Row))
    (origin : Rat) (hs : T 3 < origin) (base : 3 ≤ prev)
    (start : T prev < tail) (ok : valid origin R prev tail s) :
    ∃ p A r rs, r::rs ∈ s ∧ T r.n < A ∧ d r.n ≤ r.a ∧
      scheduleOK R p A r 0 0 (r::rs) = true := by
  induction s generalizing prev tail with
  | nil =>
    rw [valid] at ok
    have := h.nn prev
    grind
  | cons block s ih =>
    cases block with
    | nil => rw [valid] at ok; contradiction
    | cons r rs =>
      rw [valid] at ok
      have ix := indices R prev tail r rs ok.1
      have le : prev ≤ r.n := ix.elim And.left And.left
      by_cases pass : d r.n ≤ r.a
      · have v := tail_step h prev r.n r.n 0 le (by omega) (h.pos _)
        exact ⟨prev,tail,r,rs,by simp,by grind,pass,ok.1⟩
      have t : r.keep ≤ r.n+1 := by omega
      have a : r.a ≤ d r.n := by grind
      have m := tail_step h prev r.n r.keep r.a (by omega) t a
      have b := tail_step h 0 r.n r.keep r.a (by omega) t a
      rw [Nat.sub_zero] at b
      have init := tail_step h 3 r.n r.keep r.a (by omega) t a
      have next : T r.keep < nextTail origin prev tail r := by
        have q := h.first
        unfold nextTail
        grind
      obtain ⟨p,A,x,xs,mem,xh⟩ := ih _ _ (by omega) next ok.2
      exact ⟨p,A,x,xs,List.mem_cons_of_mem _ mem,xh⟩
end Private617
#print axioms Private617.tail_step
#print axioms Private617.indices
#print axioms Private617.hit

namespace Private617
def Applies (R : Nat) (T d : Nat → Rat) (s : List (List Row)) : Prop :=
  ∃ p A r rs, r::rs ∈ s ∧ T r.n < A ∧ d r.n ≤ r.a ∧
    scheduleOK R p A r 0 0 (r::rs) = true

/-- A failed block can charge every rank after any earlier prefix. -/
theorem advance {endAt : Nat} {R : Nat} {T d : Nat → Rat} {s : List (List Row)}
    (h : Profile T d) (absent : ¬ Applies R T d s) {p A r rs}
    (checked : scheduleOK R p A r 0 0 (r::rs) = true)
    (mem : r::rs ∈ s) (now : T r.n < A)
    {j : Nat} {C : Rat} (earlier : T j < C)
    (le : j ≤ endAt) (stop : endAt ≤ r.n+1) (v : Rat)
    (bound : C - r.a * ((endAt-j : Nat) : Rat) ≤ v) : T endAt < v := by
  have hp : r.a ≤ d r.n := by
    by_cases e : d r.n ≤ r.a
    · exact False.elim (absent ⟨p,A,r,rs,mem,now,e,checked⟩)
    grind
  have step := tail_step h j r.n endAt r.a le stop hp
  grind
end Private617
#print axioms Private617.advance



namespace Private617

/-- Integer sum of the first n raw deficits, numbered from zero. -/
def rawSum (b : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => rawSum b n + b n

/-- Actual residual deficit after i rows, normalized by r. -/
def rawTail (r : Nat) (b : Nat → Int) (i : Nat) : Rat :=
  ((rawSum b r - rawSum b i : Int) : Rat) / (r : Rat)

/-- The normalized deficit of the (i+1)-st row. -/
def rawRow (r : Nat) (b : Nat → Int) (i : Nat) : Rat :=
  (b i : Rat) / (r : Rat)

private theorem rawSum_bound {r : Nat} {b : Nat → Int}
    (nonneg : ∀ i, 0 ≤ b i) (zero : ∀ i, r ≤ i → b i = 0)
    (i : Nat) : rawSum b i ≤ rawSum b r := by
  have mono (m n : Nat) (le : m ≤ n) : rawSum b m ≤ rawSum b n := by
    induction n with
    | zero =>
      have e : m = 0 := by omega
      rw [e]
      exact Int.le_refl _
    | succ n ih =>
      by_cases h : m = n+1
      · rw [h]
        exact Int.le_refl _
      have step := ih (by omega)
      have pos := nonneg n
      rw [rawSum]
      omega
  by_cases le : i ≤ r
  · exact mono i r le
  induction i with
  | zero => omega
  | succ i ih =>
    rw [rawSum, zero i (by omega), Int.add_zero]
    by_cases ht : i ≤ r
    · exact mono i r ht
    exact ih ht

/-- Convert raw integer data to the rank certificate's profile and initial cut.
    The first three rows are b 0, b 1 and b 2. No graph fact is assumed
    beyond the listed integer hypotheses. -/
theorem raw_profile {r : Nat} {b : Nat → Int}
    (hr : 999 ≤ r)
    (total : rawSum b r < (r : Int))
    (seed : 417 * ((r : Int)-1) < 1000 * rawSum b 3)
    (nonneg : ∀ i, 0 ≤ b i)
    (desc : ∀ i j, i ≤ j → b j ≤ b i)
    (zero : ∀ i, r ≤ i → b i = 0) :
    Profile (rawTail r b) (rawRow r b) ∧ rawTail r b 3 < 583 / 1000 := by
  have rp : 0 < (r : Rat) := Rat.natCast_pos.mpr (by omega)
  have inv : 0 ≤ (r : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  constructor
  · constructor
    · intro i
      have le := rawSum_bound nonneg zero i
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr le)) inv
    · unfold rawTail
      rw [rawSum, Int.sub_zero, Rat.div_lt_iff rp, Rat.one_mul]
      exact Rat.intCast_lt_intCast.mpr total
    · intro i
      have eq : rawSum b r - rawSum b (i+1) + b i = rawSum b r - rawSum b i := by
        simp only [rawSum]
        omega
      unfold rawTail rawRow
      rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.intCast_add, eq]
      rfl
    · intro i j h
      exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (desc i j h)) inv
    · intro i
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (nonneg i)) inv
  · have raw : (rawSum b r - rawSum b 3) * 1000 < 583 * (r : Int) := by omega
    unfold rawTail
    rw [Rat.div_lt_iff rp]
    apply (Rat.mul_lt_mul_right (c := 1000) (by decide)).mp
    rw [Rat.mul_assoc, Rat.mul_comm (r : Rat) 1000, ← Rat.mul_assoc,
        Rat.div_mul_cancel (by decide : (1000 : Rat) ≠ 0)]
    simpa only [Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast]
      using Rat.intCast_lt_intCast.mpr raw

end Private617

#print axioms Private617.raw_profile
