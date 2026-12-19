/- Derived from SevenType.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Seven
import LowTry1760FlowDone
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6000000
set_option maxRecDepth 62000

inductive OriginKind where
  | own | alt | rest | lamp

inductive Fare where
  | A | B | C | F | X | Y | Z | skip
  deriving DecidableEq

def arcFare : OriginKind → OriginKind → Fare
  | .own,.alt | .alt,.own => .A
  | .own,.rest | .rest,.own => .B
  | .alt,.rest | .rest,.alt => .C
  | .rest,.rest => .F
  | .own,.lamp | .lamp,.own => .X
  | .alt,.lamp | .lamp,.alt => .Y
  | .rest,.lamp | .lamp,.rest => .Z
  | _,_ => .skip

def Fare.select (A B C F X Y Z : Rat) : Fare → Rat
  | .A => A
  | .B => B
  | .C => C
  | .F => F
  | .X => X
  | .Y => Y
  | .Z => Z
  | .skip => 0

variable {V : Type} [Space V] {S T : V → Prop} {x y : V} {N : V → V → Rat}

def tag (S : V → Prop) (x y i : V) :=
  if S i then OriginKind.lamp else if i=x then OriginKind.own
    else if i=y then OriginKind.alt else OriginKind.rest

def fee (S : V → Prop) (x y i j : V) :=
  if i=j then Fare.skip else arcFare (tag S x y i) (tag S x y j)

def faceFee (S T : V → Prop) (x y : V) (N : V → V → Rat) (a : Fare) :=
  tollAt T N (fun i j => if fee S x y i j=a then 1 else 0)

theorem faceNonneg (nn : ∀ i j, T i → T j → 0 ≤ N i j) (a : Fare) :
    0 ≤ faceFee S T x y N a := by
  rw [faceFee,tollAt,Rat.div_def]
  apply Rat.mul_nonneg _ (by decide +kernel)
  apply qNonneg
  intro i ti
  apply qNonneg
  intro j tj
  exact Rat.mul_nonneg (by split <;> grind) (nn i j ti tj)

def summarySeven (S T : V → Prop) (x y : V)
    (N : V → V → Rat) (nn : ∀ i j, T i → T j → 0 ≤ N i j) : Seven :=
  ⟨faceFee S T x y N .A,faceFee S T x y N .B,faceFee S T x y N .C,faceFee S T x y N .F,
   faceFee S T x y N .X,faceFee S T x y N .Y,faceFee S T x y N .Z,
   faceNonneg nn _,faceNonneg nn _,faceNonneg nn _,faceNonneg nn _,
   faceNonneg nn _,faceNonneg nn _,faceNonneg nn _⟩

theorem feeExpand (S T : V → Prop) (x y : V) (N : V → V → Rat) (A B C F X Y Z : Rat) :
    let e := faceFee S T x y N
    tollAt T N (fun i j => Fare.select A B C F X Y Z (fee S x y i j)) =
      e .A*A+e .B*B+e .C*C+e .F*F+e .X*X+e .Y*Y+e .Z*Z := by
  let t := fun i j (b : Fare) => (if fee S x y i j=b then (1:Rat) else 0)*N i j
  have step (i j : V) :
      Fare.select A B C F X Y Z (fee S x y i j)*N i j =
        t i j .A*A+t i j .B*B+t i j .C*C+t i j .F*F+t i j .X*X+t i j .Y*Y+t i j .Z*Z := by
    unfold t
    cases fee S x y i j <;> simp [Fare.select,Rat.mul_comm,Rat.add_zero,Rat.zero_add]
  dsimp only [faceFee,tollAt]
  simp only [step,qAdd,qRight]
  unfold t
  simp only [Rat.div_def]
  grind

def myRates (S : V → Prop) (x y : V) (t u j : Rat) (i : V) :=
  if S i then j else if i=x then 1 else if i=y then t else u

def OriginKind.rate (t u j : Rat) : OriginKind → Rat
   | .own => 1
   | .alt => t
   | .rest => u
   | .lamp => j

theorem arcBound (a b : OriginKind) (t u j : Rat) :
    Fare.select t u (t*u) (u*u) j (t*j) (u*j) (arcFare a b) ≤
      OriginKind.rate t u j a*OriginKind.rate t u j b := by
  cases a <;> cases b <;> dsimp only [arcFare,Fare.select,OriginKind.rate]
    <;> first | exact qSquare _ | grind

omit [Space V] in
theorem ratePoint (S : V → Prop) (x y i : V) (t u j : Rat) :
    OriginKind.rate t u j (tag S x y i) = myRates S x y t u j i := by
  unfold tag myRates
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.feeExpand
