/- Derived from LightRates.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LightSplit
import LowTry1760ReadyOffers
import LowTry1760TierCost
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6100000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W S T : V → Prop} {B : V → V → Prop}
variable {R U e eta high b a g Q cap total : Rat} {r : Int}
variable {M v : V → Rat} {t u q j k : Rat} {x y : V}

structure Allocation (G : Graph V) (P L H W S : V → Prop) (B : V → V → Prop)
    (M : V → Rat) (r : Int) (R U e eta high b a g Q cap total : Rat) : Prop where
  basis : LightPrice G P L H W B r R U e eta high b a g
  sub : ∀ i, S i → L i
  pair : size S ≤ 2
  norm : ∀ i, L i → 0 ≤ M i ∧ M i ≤ cap
  fee : rows L M ≤ Q
  scale : 0 ≤ cap ∧ cap ≤ 1
  limit : rows L (fun i => shortBy (sole G P i) r R) ≤ total

variable (h : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
include h

theorem Allocation.weight (vv : ∀ i, P i → 0 ≤ v i ∧ v i ≤ 1)
    (jj : 0 ≤ j ∧ j ≤ 1) :
    ∀ i, P i → 0 ≤ assignedRate L S M v j i ∧ assignedRate L S M v j i ≤ 1 := by
  intro i pi
  unfold assignedRate
  by_cases li : L i
  · rw [if_pos li]
    split
    · exact jj
    exact ⟨(h.norm i li).1,Rat.le_trans (h.norm i li).2 h.scale.2⟩
  rw [if_neg li]
  exact vv i pi

theorem Allocation.reserve
    (vv : ∀ i, P i → 0 ≤ v i ∧ v i ≤ 1)
    (jj : 0 ≤ j ∧ j ≤ 1) (kk : 0 ≤ k) (casesK : j=k ∨ size S ≤ 1)
    (l : H x) (m : H y) (ne : x≠y)
    (top : v x=1) (next : v y=t)
    (rest : ∀ i, H i → i≠x → i≠y → v i=u)
    (eq : t*q=u) (lo : 0 ≤ t) (thin : 0 ≤ u ∧ u ≤ 1) :
    ∃ A D, Charges G P L H W (restLights L S) A D B r (assignedRate L S M v j)
      x y R U e eta high Q (min (a*Q) (cap*total)) a t u q j k := by
  let w := assignedRate L S M v j
  obtain ⟨A,D,ax,dy,oneA,oneD,vanish,part⟩ := specialSplit h.sub h.pair
  have ns (i : V) (hi : H i) : w i=v i := by
    unfold w assignedRate
    rw [if_neg ((jointFacts h.basis.joint i).2.1 hi)]
  have sa (i : V) (si : S i) : w i=j := by
    unfold w assignedRate
    rw [if_pos (h.sub i si),if_pos si]
  have nd (i : V) (di : D i) : w i=k := by
    rw [sa i (dy i di)]
    exact casesK.resolve_right (fun e => vanish e i di)
  have wo (i : V) (oi : restLights L S i) : w i=M i := by
    unfold w assignedRate
    rw [if_pos oi.1,if_neg oi.2]
  have cA := oneSlot h.basis.pa jj.1 oneA
    (fun i ai => h.basis.short i (h.sub i (ax i ai))) (fun i ai => sa i (ax i ai))
  have cD := oneSlot h.basis.pa kk oneD
    (fun i di => h.basis.short i (h.sub i (dy i di))) nd
  have cO := cappedLand h.basis.pa h.scale.1 (A:=restLights L S)
    (fun _ oi => oi.1) h.basis.short h.norm wo h.fee h.limit Rat.le_refl
  have c : 2 ≤ (size H:Rat) := by
    simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr (size2 l m ne)
  exact ⟨A,D,h.basis.frame,h.basis.tangents,h.basis.heavy,h.basis.joint,h.basis.split,
    h.basis.unit,h.basis.eps,c,h.basis.debt,h.weight vv jj,l,m,ne,(ns x l).trans top,
    (ns y m).trans next,fun i a f e => (ns i a).trans (rest i a f e),eq,lo,thin,part,
    oneA,oneD,h.basis.pg,⟨h.basis.dg,h.basis.dx⟩,cO.1,cA.1,cD.1,cO.2,cA.2,cD.2⟩

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Allocation.reserve
