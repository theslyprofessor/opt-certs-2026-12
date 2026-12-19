/- Derived from RankBand.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankClass
import LowNewRankGates

/-! Classifying an arbitrary finite set of pivots into three tariff
    classes. Every check on senders has only three entries, and only
    the ordinary class can occur at both ends of a charge. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 4400000
set_option maxRecDepth 14000

inductive Band where
  | first
  | second
  | rest
  deriving DecidableEq

structure Table (α : Type) where
  first : α
  second : α
  rest : α

def Table.get {α : Type} (T : Table α) : Band → α
  | .first => T.first
  | .second => T.second
  | .rest => T.rest

def Box.low (B : Box) : Band → Rat
  | .first => B.a
  | .second => B.x
  | .rest => 0

def Box.upper (B : Box) : Band → Rat
  | .first => B.b
  | .second => B.y
  | .rest => B.h

def Box.single (B : Box) (b : Band) : Rat := (1+B.low b-B.E)/2

def Thresholds.atDest (t : Thresholds) : Band → Rat
  | .first => t.toD
  | .second => t.toY
  | .rest => t.light

def Thresholds.route (t : Thresholds) (src : Band) : Band → Rat
  | .first => if src=.second then t.fromY else t.toD
  | .second => if src=.first then t.fromD else t.toY
  | .rest => t.light

def Others (b : Band) (p : Band → Prop) : Prop :=
  (b=.first ∨ p .first) ∧ (b=.second ∨ p .second) ∧ p .rest

instance (b : Band) (p : Band → Prop) [DecidablePred p] : Decidable (Others b p) := by
  unfold Others;infer_instance

variable {V : Type} {D Y i j : V} {P : V → Prop}

def band (D Y i : V) : Band :=
  if i=D then .first else if i=Y then .second else .rest

theorem bandD (D Y : V) : band D Y D=.first := by rw [band,if_pos rfl]

theorem bandY (dy : D≠Y) : band D Y Y=.second := by
  rw [band,if_neg (Ne.symm dy),if_pos rfl]

theorem bandRest (h : senders (senders P D) Y i) : band D Y i=.rest := by
  rw [band,if_neg h.1.2,if_neg h.2]

theorem firstBand : band D Y i = .first ↔ i=D := by
  unfold band
  split
  · grind
  split <;> grind

theorem secondBand (dy : D≠Y) : band D Y i = .second ↔ i=Y := by
  unfold band
  split
  · grind
  split <;> grind

theorem Others.accept {p : Band → Prop}
    (h : Others (band D Y j) p) (dy : D≠Y) (ij : i≠j) : p (band D Y i) := by
  by_cases a : i=D
  · subst i
    rw [bandD]
    exact h.1.resolve_left (fun z => ij (firstBand.mp z).symm)
  by_cases b : i=Y
  · subst i
    rw [bandY dy]
    exact h.2.1.resolve_left (fun z => ij ((secondBand dy).mp z).symm)
  rw [band,if_neg a,if_neg b]
  exact h.2.2

theorem thresholdBand (t : Thresholds) (dy : D≠Y) (i j : V) :
    chooseThresholds t D Y i j = t.route (band D Y i) (band D Y j) := by
  by_cases d : j=D
  · subst j
    rw [chooseThresholds,if_pos rfl,bandD,Thresholds.route]
    simp only [secondBand dy]
  by_cases y : j=Y
  · subst j
    rw [chooseThresholds,if_neg d,if_pos rfl,bandY dy,Thresholds.route]
    simp only [firstBand]
  have b : band D Y j=.rest := by rw [band,if_neg d,if_neg y]
  rw [chooseThresholds,if_neg d,if_neg y,b,Thresholds.route]

variable [Space V] {G : Graph V} {π : V → V} {r : Int} {e : Rat}
  {B : Box} {t : Thresholds} {L : Table Limits}

structure Regions (G : Graph V) (P : V → Prop) (r : Int) (π : V → V)
    (e : Rat) (D Y : V) (B : Box) (t : Thresholds) (L : Table Limits) : Prop where
  frame : Frame G P r
  cliqueCap : cap G (allV V) r
  unit : e*((r-1:Int):Rat)=1
  pos : 0 < e
  small : e ≤ B.E
  fit : Fits B P D Y (deficit G P r e)
  gate : Gates G P r (rawThreshold (chooseThresholds t D Y) e)
  choose : cheapest G P π
  holds : ∀ i, P i → Holds (L.get (band D Y i))
    (deficit G P r e i) (owned G P π e i) (missing G π e i)

theorem Regions.limits (g : Regions G P r π e D Y B t L) (pi : P i) :
    B.low (band D Y i) ≤ deficit G P r e i ∧ deficit G P r e i ≤ B.upper (band D Y i) := by
  by_cases a : i=D
  · subst i
    rw [bandD]
    exact g.fit.peak
  by_cases b : i=Y
  · subst i
    rw [bandY g.fit.diff]
    exact g.fit.next
  rw [band,if_neg a,if_neg b]
  exact ⟨deficitPos g.frame (Rat.le_of_lt g.pos) pi,g.fit.rest i pi a b⟩

theorem Regions.lightBudget (g : Regions G P r π e D Y B t L) :
    rows (senders (senders P D) Y) (deficit G P r e) ≤ 1-B.a-B.x := by
  have b := deficitBudget g.frame (Rat.le_of_lt g.pos) g.unit
  have pY : senders P D Y := ⟨g.fit.snd,Ne.symm g.fit.diff⟩
  rw [rowsFocus g.fit.fst,rowsFocus pY] at b
  have := g.fit.peak.1
  have := g.fit.next.1
  grind

theorem Regions.single (g : Regions G P r π e D Y B t L) (pj : P j) :
    2*B.single (band D Y j) ≤ e*(top G P r j:Rat) := by
  have := (g.limits pj).1
  have := g.small
  rw [topScaled G P g.unit]
  unfold Box.single
  grind

end Private617.Rank
#print axioms Private617.Rank.Regions.lightBudget
#print axioms Private617.Rank.thresholdBand
