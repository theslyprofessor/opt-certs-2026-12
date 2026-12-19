/- Derived from FeeGraph.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Clan
import LowTry1760ScaleFee
import LowTry1760ReturnCopies
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4600000
set_option maxRecDepth 60000

variable {V U J : Type} [Space V] [Space U] [Space J]
variable {G : Graph V} {P L W : V → Prop} {F : Graph (V × U)}
variable {S : J → Prop} {C : J → V × U → Prop}
variable {r : Int} {w : V → Rat} {ρ R α M x eta e count width δ τ : Rat}

omit [Space U] [Space J] in
theorem allCopies (W : V → Prop) (T : Type) [Space T] :
    size (fun z : V × T => W z.1) = size W * num T := by
  unfold size
  rw [sumPairs]
  simp only [const,mul]
  exact Int.mul_comm _ _

theorem scaledSum (s : IsSplit (fun z : V × U => W z.1) S C)
    (hρ : (num U:Rat)*ρ=R) (r : Int) :
    (onS S (fun i => r*num U-size (C i)):Rat)*ρ =
      -(((size W-size S*r:Int):Rat)*R) := by
  have q : onS S (fun i => size (C i)) = size W * num U := by
    simpa only [onConst,Int.mul_one,allCopies] using (s (fun _ => 1)).symm
  rw [onSub,onConst,q,←hρ]
  simp only [Rat.intCast_sub,Rat.intCast_mul]
  grind

omit [Space J] in
theorem scaleLand (hρ : (num U:Rat)*ρ=R) (r : Int) (w : V → Rat)
    (G : Graph V) (P L : V → Prop) (M : Rat) :
    ((num U:Rat)*deficit G P L r (fun i => M*w i))*ρ =
      M*(deficit G P L r w*R) := by
  have a : deficit G P L r (fun i => M*w i) = M*deficit G P L r w := by
    unfold deficit
    rw [←qMul]
    exact qEq fun _ _ => Rat.mul_assoc _ _ _
  rw [a,←hρ]
  grind

omit [Space V] [Space U] in
theorem selectSquare (S : J → Prop) (d : J → Int) :
    0 ≤ (onS S (fun i => d i*d i):Rat) := by
  rw [←qCast]
  apply qNonneg
  intro i _
  rw [Rat.intCast_mul]
  exact qSquare _

theorem chargedFee (price : subunion G P L W r w F)
    (extendsG : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (s : IsSplit (fun z : V × U => W z.1) S C)
    (space : size S+size L ≤ r) (small : 1 ≤ (size S:Rat))
    (large : 1 < M) (caps : ∀ i, L i → M*w i ≤ 1)
    (lo : 0 < α) (hi : α ≤ 1)
    (hρ : (num U:Rat)*ρ=R) (unit : (r:Rat)*R=1) (nn : 0 ≤ R) (re : R ≤ e)
    (px : ((size W-size S*r:Int):Rat)*R ≤ x)
    (pe : -eta ≤ ((size W-size S*r:Int):Rat)*R)
    (sum : 0 ≤ M*rows L w ∧ M*rows L w ≤ count)
    (land : 0 ≤ M*(deficit G P L r w*R) ∧ M*(deficit G P L r w*R) ≤ width) :
    let H := pull G (@Prod.fst V U)
    let f := (onS S (fun i => vol F (C i)-vol H (C i)):Rat)
    let b := (debtIn H S C:Rat)
    M*α*(f*ρ*ρ) ≤ α*(b*ρ*ρ) + feeNumer α x eta width count (size S:Rat) e := by
  intro H f b
  have sep : separated S C := fun _ _ _ i j a b => s.unique i j a b
  have a := cTwo price sep extendsG (fun _ _ i z => s.inside i z) space
    (Rat.le_of_lt large) caps (Rat.le_of_lt lo) hi
  have pn : ((num U:Rat)*(num U:Rat)*(r:Rat))*ρ*ρ=R := by
    calc
      _ = ((num U:Rat)*ρ)*((r:Rat)*((num U:Rat)*ρ)) := by grind
      _ = _ := by rw [hρ,unit,Rat.mul_one]
  have q := scaledSum s hρ r
  have t := scaleLand hρ r w G P L M
  have y := selectSquare S (fun i => r*num U-size (C i))
  exact feeScale (E:=(num U:Rat)*(num U:Rat)*(r:Rat))
    (S:=(onS S (fun i => r*num U-size (C i)):Rat)) (ρ:=ρ)
    (D:=(num U:Rat)*deficit G P L r (fun i => M*w i))
    (T:=rows L (fun i => M*w i)) (b:=b) (f:=f)
    small (Rat.le_of_lt lo) (by rw [pn]; exact nn)
    (by rw [pn]; exact re) (by rw [q]; grind) (by rw [q]; grind)
    (by rw [t]; exact land.1) (by rw [t]; exact land.2)
    (by rw [qMul]; exact sum.1) (by rw [qMul]; exact sum.2) y a

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.chargedFee
