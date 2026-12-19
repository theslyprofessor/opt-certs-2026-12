/- Derived from BundleChoice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BundleMean
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4300000
set_option maxRecDepth 60000

variable {V J : Type} [Space V] [Space J]
variable {H : J → Prop} {p : J → V → Rat}

def pinLaw (p : J → V → Rat) (i : J) (x : V) (j : J) :=
  if j=i then singleLaw x else p j

def bundleScore (H : J → Prop) (p : J → V → Rat) (F : J → J → V → V → Rat) :=
  rows H (fun i => rows H (fun j =>
    meanRow (p i) (fun x => meanRow (p j) (F i j x))))

variable (F : J → J → V → V → Rat) (diag : ∀ i x y, F i i x y=F i i x x)

include diag in
theorem pinScore (law : ∀ i, H i → BundleLaw (p i)) {i : J} (hi : H i) :
    meanRow (p i) (fun x => bundleScore H (pinLaw p i x) F) = bundleScore H p F := by
  unfold bundleScore
  rw [meanRows]
  apply qEq
  intro j _
  rw [meanRows]
  apply qEq
  intro k _
  by_cases a : j=i
  · subst j
    by_cases b : k=i
    · subst k
      have z : ∀ x, F i i x = fun _ => F i i x x := fun x => funext (diag i x)
      simp only [pinLaw,if_true,meanSingle]
      apply congrArg (meanRow (p i))
      funext x
      exact (meanConst (law i hi) (F i i x x)).symm.trans
        (congrArg (meanRow (p i)) (z x).symm)
    · simp only [pinLaw,if_true,if_neg b,meanSingle]
  · by_cases b : k=i
    · subst k
      simp only [pinLaw,if_true,if_neg a,meanSingle]
      exact meanSwap (p i) (p j) (fun x y => F j i y x)
    · simp only [pinLaw,if_neg a,if_neg b,meanConst (law i hi)]

include diag in
private theorem chooseOn (l : List J) (p : J → V → Rat)
    (law : ∀ i, H i → BundleLaw (p i)) :
    ∃ q : J → V → Rat, bundleScore H q F ≤ bundleScore H p F ∧
      (∀ i x, H i → 0 < q i x → 0 < p i x) ∧
      (∀ i, H i → i ∈ l → ∃ x, q i=singleLaw x) ∧
      ∀ i, i ∉ l → q i=p i := by
  induction l generalizing p with
  | nil => exact ⟨p,Rat.le_refl,fun _ _ _ h => h,by simp,fun _ _ => rfl⟩
  | cons i l ih =>
    by_cases hi : H i
    · obtain ⟨a,hp,cost⟩ := (law i hi).pick (fun x => bundleScore H (pinLaw p i x) F)
      rw [pinScore F diag law hi] at cost
      have ok (j : J) (hj : H j) : BundleLaw (pinLaw p i a j) := by
        unfold pinLaw
        split
        · exact sampleSingle _
        · exact law j hj
      obtain ⟨q,d,s,t,out⟩ := ih _ ok
      have back (b : V) (hb : 0 < q i b) : b=a := by
        have h := s i b hi hb
        by_cases e : b=a
        · exact e
        · simp [pinLaw,singleLaw,neg e] at h
      refine ⟨q,Rat.le_trans d cost,?_,?_,?_⟩
      · intro j x hj xq
        by_cases e : j=i
        · subst j
          rw [back x xq]
          exact hp
        · simpa only [pinLaw,if_neg e] using s j x hj xq
      · intro j hj h
        by_cases e : j ∈ l
        · exact t j hj e
        · have hji := (List.mem_cons.mp h).resolve_right e
          subst j
          exact ⟨a,by rw [out i e,pinLaw,if_pos rfl]⟩
      · intro j h
        have ne : j≠i := fun e => h (List.mem_cons.mpr (Or.inl e))
        rw [out j (fun e => h (List.mem_cons.mpr (Or.inr e))),pinLaw,if_neg ne]
    · obtain ⟨q,d,s,t,out⟩ := ih _ law
      exact ⟨q,d,s,fun j hj h => t j hj ((List.mem_cons.mp h).resolve_left
        (fun e => hi (e ▸ hj))),fun j h => out j (fun e => h (List.mem_cons.mpr (Or.inr e)))⟩

include diag in
/-- A supported selection with total ordered pair costs no greater than
the independent average. Each option may be an entire replacement bundle.
A diagonal entry represents a unary charge only. -/
theorem bundleChoice (defaultPoint : V) (law : ∀ i, H i → BundleLaw (p i)) :
    ∃ t : J → V, (∀ i, H i → 0 < p i (t i)) ∧
      rows H (fun i => rows H (fun j => F i j (t i) (t j))) ≤ bundleScore H p F := by
  obtain ⟨q,cost,sub,pin,_⟩ := chooseOn F diag Space.points p law
  have pick (i : J) : ∃ x, H i → q i=singleLaw x := by
    by_cases a : H i
    · obtain ⟨x,h⟩ := pin i a (Space.complete i)
      exact ⟨x,fun _ => h⟩
    · exact ⟨defaultPoint,fun h => (a h).elim⟩
  let t := fun i => Classical.choose (pick i)
  have e (i : J) (h : H i) : q i=singleLaw (t i) := Classical.choose_spec (pick i) h
  refine ⟨t,?_,?_⟩
  · intro i hi
    apply sub i _ hi
    rw [e i hi,singleLaw,pos (show t i=t i from rfl),Rat.intCast_ofNat]
    grind
  · apply Rat.le_trans _ cost
    unfold bundleScore
    apply qMono
    intro i hi
    apply qMono
    intro j hj
    rw [e i hi,e j hj,meanSingle,meanSingle]
    exact Rat.le_refl

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.bundleChoice
