/- Derived from LightOffers.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760DiscountBridge

/-! Formula for the light offer at the selected threshold. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5300000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {r : Int} {ρ e l u : Rat} {v : Row} {i : V} {A : V → V → Prop} {k : V → Int}

def lightQuota (v : Row) (l : Rat) := if l=v.l then v.q else v.Q
def lightBase (v : Row) (e l : Rat) := l-lightQuota v l/2-extraL v-e
def lightDenom (v : Row) (e l : Rat) :=
  if l=v.l then v.l+v.a-e-v.q/2 else l-e-v.Q/2

theorem discountedOffer (g : LightGuard v e) (pρ : 0 < ρ) (ep : ρ ≤ e)
    (unit : (r:Rat)*ρ=1) (frame : Frame G P r)
    (t : Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)))
    (slots : Places (r-size (sole G P i)) (k i) (1-v.w-v.p0))
    (li : L i) (defn : u=((r-size (sole G P i):Int):Rat)*ρ)
    (mass : (size (sole G P i):Rat)*ρ=1-u)
    (nn : 0 ≤ u) (ua : u ≤ v.a)
    (label : Chosen G P W i v ρ e l) (sm : l < v.l) :
    ∃ f, Earned G (lightPart G P A i) (sole G P i) ρ l
      (l-v.Q/2-extraL v-e) v.Q (l-e-v.Q/2) f := by
  obtain ⟨full,x,low,high,cap,guard⟩ := discountWitness g pρ unit t li label sm
  have p := Rat.le_of_lt pρ
  have eq : addedMass A ρ i = (k i:Rat)*ρ := by rw [addedMass,full]
  obtain ⟨uv,va,vb⟩ := floorMass p ep g.scale (Rat.le_of_lt g.upper) g.factor slots defn eq
  have lim := (assignmentUpper t g p slots li defn ua).2.2
  obtain ⟨sizeB,funds⟩ := actualReserve p (frame.rows i (t.sub i li)) (assignedCut t li)
    mass (show (size (A i):Rat)*ρ=addedMass A ρ i from rfl) cap
  have s : lower v e < v.l := by have := label.low; grind
  obtain ⟨pc,slopeBudget,slope⟩ := g.savings s
  have h := surplusDeduction ep (Rat.le_of_lt g.above) pc low high nn ua uv va vb
    slopeBudget slope funds
  have cost := Rat.le_trans h (show 2*v.a*x+v.a*v.a-
      2*discount v e*max 0 (v.a*(factorL v-1)-e) ≤ 2*v.Q*(l-e-v.Q/2) by
    change 2*v.a*x+v.a*v.a-2*discount v e*max 0 (extraL v-e) ≤ _
    have he : saved v e=discount v e*max 0 (extraL v-e) := rfl
    rw [he] at guard
    grind)
  have q := g.pDisc
  have l0 := label.low
  exact discountIssue frame p unit ep (Rat.le_of_lt g.pQ) (by grind)
    (fun _ a => Or.inl a) sizeB (by grind) lim cost

theorem lightOffer (g : LightGuard v e) (pρ : 0 < ρ) (ep : ρ ≤ e)
    (unit : (r:Rat)*ρ=1) (frame : Frame G P r)
    (t : Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)))
    (slots : Places (r-size (sole G P i)) (k i) (1-v.w-v.p0))
    (li : L i) (ua : ((r-size (sole G P i):Int):Rat)*ρ ≤ v.a)
    (label : Chosen G P W i v ρ e l) :
    ∃ f, Earned G (lightPart G P A i) (sole G P i) ρ l
      (lightBase v e l) (lightQuota v l) (lightDenom v e l) f := by
  let u := ((r-size (sole G P i):Int):Rat)*ρ
  have p := Rat.le_of_lt pρ
  have nn : 0 ≤ u := Rat.mul_nonneg
    (Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr (frame.limit i (t.sub i li)))) p
  have mass : (size (sole G P i):Rat)*ρ=1-u := by
    unfold u
    rw [Rat.intCast_sub]
    grind
  have up := (assignmentUpper t g p slots li (u:=u) rfl ua).2.2
  have sizeB := lightSize t li mass
  by_cases h : l=v.l
  · subst l
    rw [lightBase,lightDenom,lightQuota,if_pos rfl,if_pos rfl]
    have q := g.pFull
    exact fullIssue frame p unit ep g.pq g.uq (by grind) g.full (frame.rows i (t.sub i li))
      (fun _ a => Or.inl a) mass nn ua (by grind)
  rw [lightBase,lightDenom,lightQuota,if_neg h,if_neg h]
  have b := label.high
  exact discountedOffer g pρ ep unit frame t slots li rfl mass nn ua label (by grind)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.lightOffer
