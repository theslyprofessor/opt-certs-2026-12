import RankBridge

/-! Direct certificates for failure caps and owner intervals.
    This removes the six-step feedback loop of the external search.
    The upper endpoint has a strict guard, the returned cap a weak one.
    Negative caps certify that no failure is possible. -/
namespace Private617.Rank
set_option maxHeartbeats 3000000

def loss (w : Rat) : Rat := max 0 w*max 0 w

theorem lossTangent (u v : Rat) :
    loss u+2*max 0 u*(v-u) ≤ loss v := by
  let x := max 0 u
  let y := max 0 v
  have p : 0 ≤ x := by unfold x;grind
  have q : v ≤ y := by unfold y;grind
  have k := Rat.mul_le_mul_of_nonneg_left q p
  have m : x*u=x*x := by
    by_cases h : 0 ≤ u
    · have a : x=u := by unfold x;grind
      rw [a]
    have a : x=0 := by unfold x;grind
    rw [a,Rat.zero_mul,Rat.zero_mul]
  have sq : 0 ≤ (x-y)*(x-y) := by
    by_cases h : 0 ≤ x-y
    · exact Rat.mul_nonneg h h
    have g : 0 ≤ y-x := by grind
    have := Rat.mul_nonneg g g
    grind
  change x*x+2*x*(v-u) ≤ y*y
  grind

/-- The lower failure obstruction and the upper owner inequality
    give a convex comparison. A tangent at the actual offending row
    separates it from at least one of the two checked endpoints. -/
theorem chordCap {o v m R C b : Rat}
    (om : o ≤ m)
    (present : R*o ≤ C+loss (b+o))
    (lower : C+loss (b+v) ≤ R*v)
    (upper : C+loss (b+m) < R*m) : o ≤ v := by
  apply Classical.byContradiction
  intro f
  by_cases h : R ≤ 2*max 0 (b+o)
  · have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ m-o by grind)
    have := lossTangent (b+o) (b+m)
    grind
  have := Rat.mul_pos (show 0 < R-2*max 0 (b+o) by grind) (show 0 < o-v by grind)
  have := lossTangent (b+o) (b+v)
  grind

def CapOK (t B β J K m v : Rat) : Prop :=
  m ≤ v ∨
  (m < t ∧ 2*J*(1+K)-t*t+loss (β-t+v) ≤ 2*(B-t)*v ∧
    2*J*(1+K)-t*t+loss (β-t+m) < 2*(B-t)*m)

instance (t B β J K m v : Rat) : Decidable (CapOK t B β J K m v) := by
  unfold CapOK; infer_instance

theorem capAtFailure {t B β J K m v o c U s : Rat}
    (om : o ≤ m)
    (owner : 2*s ≤ 2*J*(1+K)-2*B*o+o*o)
    (pa : 0 ≤ U) (env : Envelope (t-o) U s)
    (fail : s < c) (cost : c ≤ β*U)
    (cert : CapOK t B β J K m v) : o ≤ v := by
  rcases cert with a|⟨a,b,d⟩
  · exact Rat.le_trans om a
  have h := failureBound pa (show 0 < t-o by grind) env fail cost
  apply chordCap om _ b d
  unfold loss
  rw [show β-t+o=β-(t-o) by grind]
  grind

def obstruct (t β v : Rat) :=
  let u := max 0 (t-v)
  max 0 (u*u-loss (β-u))/2

theorem directAtFailure {t B β J K m v o c U s : Rat}
    (om : o ≤ m) (hs : 0 ≤ s)
    (owner : 2*s ≤ 2*J*(1+K)-2*B*o+o*o)
    (pa : 0 ≤ U) (env : Envelope (t-o) U s)
    (cost : c ≤ β*U)
    (cert : CapOK t B β J K m v)
    (test : v < o ∨ c ≤ obstruct t β v) : c ≤ s := by
  apply Classical.byContradiction
  intro no
  have h : s < c := by grind
  have cap := capAtFailure om owner pa env h cost cert
  rcases test with f|f
  · grind
  have lb := failureAtCap pa env h cost hs cap
  dsimp only at lb
  unfold obstruct loss at f
  grind

structure Piece (α : Type) where
  lo : Rat
  hi : Rat
  data : α

/-- Both the four cost pieces and the split's owner intervals can use
    the same coverage proof. Gaps fail, while overlaps are harmless. -/
def covers {α : Type} (a b : Rat) : List (Piece α) → Bool
  | [] => decide (b < a)
  | x::xs => decide (x.lo ≤ a) && (decide (b ≤ x.hi) || covers x.hi b xs)

theorem coversGet {α : Type} {xs : List (Piece α)} {a b y : Rat}
    (ok : covers a b xs = true) (lo : a ≤ y) (hi : y ≤ b) :
    ∃ x ∈ xs, x.lo ≤ y ∧ y ≤ x.hi := by
  induction xs generalizing a with
  | nil =>
    simp only [covers,decide_eq_true_eq] at ok
    grind
  | cons x xs ih =>
    simp only [covers,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    by_cases good : y ≤ x.hi
    · exact ⟨x,List.mem_cons_self, Rat.le_trans ok.1 lo,good⟩
    obtain ⟨z,hz,hk⟩ := ih (ok.2.resolve_left (fun q => good (Rat.le_trans hi q))) (by grind)
    exact ⟨z,List.mem_cons_of_mem _ hz,hk⟩

end Private617.Rank
#print axioms Private617.Rank.capAtFailure
#print axioms Private617.Rank.directAtFailure
#print axioms Private617.Rank.coversGet
