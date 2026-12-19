/- Derived from RestoreFee.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FeeGraph
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4800000
set_option maxRecDepth 60000

variable {V U J : Type} [Space V] [Space U] [Space J]
variable {G : Graph V} {P L W : V → Prop} {F : Graph (V × U)}
variable {S : J → Prop} {C : J → V × U → Prop}
variable {r : Int} {w : V → Rat} {ρ R α M x eta e count width δ τ : Rat}

theorem chargedDebt (B F : Graph (V × U)) (S : J → Prop) (C : J → V × U → Prop) :
    (debtIn B S C:Rat) - (onS S (fun i => vol F (C i)-vol B (C i)):Rat) =
      (debtIn F S C:Rat) := by
  have d : debtIn B S C - onS S (fun i => vol F (C i)-vol B (C i)) =
      debtIn F S C := by
    unfold debtIn
    rw [←onSub]
    apply onEq
    intro i _
    unfold debt
    omega
  rw [←Rat.intCast_sub,d]

theorem backScale (s : IsSplit (fun z : V × U => W z.1) S C)
    (n : 0 < num U) (hp : (num U:Rat)*ρ=R) (G : Graph V) :
    ∃ D, LeastDebt G W S D ∧
      (debtIn G S D:Rat)*R*R/2 ≤ (debtIn (pull G Prod.fst) S C:Rat)*ρ*ρ/2 := by
  obtain ⟨D,b,q⟩ := returnCopies G n s
  refine ⟨D,b,?_⟩
  have y := Rat.intCast_le_intCast.mpr q
  rw [Rat.intCast_mul,Rat.intCast_mul] at y
  have z := Rat.mul_le_mul_of_nonneg_right y (qSquare ρ)
  rw [←hp]
  apply canR (show (0:Rat)<2 by grind)
  rw [Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
  grind

/-- The α-selected price now controls a genuine minimum-debt partition
on the original vertices. The sole graph estimate here left to the
pivot argument is an upper bound on internal missing pairs for F. -/
theorem restoreFee (price : subunion G P L W r w F)
    (extendsG : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (s : IsSplit (fun z : V × U => W z.1) S C) (n : 0 < num U)
    (space : size S+size L ≤ r) (small : 1 ≤ (size S:Rat))
    (large : 1 < M) (caps : ∀ i, L i → M*w i ≤ 1)
    (lo : 0 < α) (hi : α ≤ 1)
    (hρ : (num U:Rat)*ρ=R) (unit : (r:Rat)*R=1) (nn : 0 ≤ R) (re : R ≤ e)
    (px : ((size W-size S*r:Int):Rat)*R ≤ x)
    (pe : -eta ≤ ((size W-size S*r:Int):Rat)*R)
    (sum : 0 ≤ M*rows L w ∧ M*rows L w ≤ count)
    (land : 0 ≤ M*(deficit G P L r w*R) ∧ M*(deficit G P L r w*R) ≤ width)
    (internal : (debtIn F S C:Rat)*ρ*ρ ≤ 2*(τ*δ)) :
    ∃ D, LeastDebt G W S D ∧ (debtIn G S D:Rat)*R*R/2 ≤
      feeNumer α x eta width count (size S:Rat) e/(2*α*(M-1)) + (M*τ/(M-1))*δ := by
  have avg := chargedFee price extendsG s space small large caps lo hi hρ unit nn re
    px pe sum land
  obtain ⟨D,b,q⟩ := backScale s n hρ G
  have diff := chargedDebt (pull G Prod.fst) F S C
  rw [←diff] at internal
  refine ⟨D,b,Rat.le_trans q (extractFee large lo avg ?_)⟩
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.backScale
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.restoreFee
