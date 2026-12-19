import RatRows
noncomputable section
open Classical
namespace FixGraph.Front.Replacement

set_option maxHeartbeats 2600000
set_option maxRecDepth 60000
variable {V : Type}

def replaceAt (w : V → Rat) (i : V) (b : Rat) (x : V) := if x=i then b else w x

def SeparateAffine (F : (V → Rat) → Rat) : Prop :=
  ∀ (w : V → Rat) (i : V),
    F w = (1-w i)*F (replaceAt w i 0)+w i*F (replaceAt w i 1)

theorem linearAff (i : V) (c : Rat) :
    SeparateAffine (fun w => w i * c) := by
  intro w j
  by_cases p : i=j <;> simp [replaceAt,p] <;> grind

theorem bilinearAff (i j : V) (c : Rat) (d : i=j → c=0) :
    SeparateAffine (fun w => w i*w j*c) := by
  intro w k
  by_cases p : i=k
  · by_cases q : j=k
    · simp [d (p.trans q.symm),Rat.zero_add]
    · simp [replaceAt,p,q] <;> grind
  · by_cases q : j=k <;> simp [replaceAt,p,q] <;> grind

theorem addAff {F H : (V → Rat) → Rat} (a : SeparateAffine F) (b : SeparateAffine H) :
    SeparateAffine (fun w => F w + H w) := by
  intro w i
  have x := a w i
  have y := b w i
  grind

theorem sumAff [Space V] {F : V → (V → Rat) → Rat} (L : V → Prop)
    (a : ∀ j, SeparateAffine (F j)) :
    SeparateAffine (fun w => rows L (fun j => F j w)) := by
  intro w i
  rw [←qMul,←qMul,←qAdd]
  exact qEq fun j _ => a j w i

private theorem oneCorner {F : (V → Rat) → Rat} (a : SeparateAffine F)
    (w : V → Rat) (i : V) (lo : 0 ≤ w i) (hi : w i ≤ 1) :
    ∃ c : Rat, (c=0 ∨ c=1) ∧ F w ≤ F (replaceAt w i c) := by
  have b := a w i
  by_cases e : F (replaceAt w i 0) ≤ F (replaceAt w i 1)
  · refine ⟨1,Or.inr rfl,?_⟩
    have t := Rat.mul_le_mul_of_nonneg_left e (show 0 ≤ 1-w i by grind)
    grind
  · refine ⟨0,Or.inl rfl,?_⟩
    have t := Rat.mul_le_mul_of_nonneg_left
      (show F (replaceAt w i 1) ≤ F (replaceAt w i 0) by grind) lo
    grind

private theorem roundList {L : V → Prop} {F : (V → Rat) → Rat} (a : SeparateAffine F)
    (l : List V) (w : V → Rat) (b : ∀ i, L i → 0 ≤ w i ∧ w i ≤ 1) :
    ∃ t : V → Rat, F w ≤ F t ∧ (∀ i, L i → i ∈ l → t i=0 ∨ t i=1) ∧
      ∀ i, i ∉ l → t i=w i := by
  induction l generalizing w with
  | nil => exact ⟨w,Rat.le_refl,by simp,by simp⟩
  | cons i l ih =>
    by_cases li : L i
    · obtain ⟨c,k,v⟩ := oneCorner a w i (b i li).1 (b i li).2
      let y := replaceAt w i c
      have by' (j : V) (lj : L j) : 0 ≤ y j ∧ y j ≤ 1 := by
        by_cases ji : j=i
        · simp only [y,replaceAt,ji,if_true]
          grind
        · simpa only [y,replaceAt,if_neg ji] using b j lj
      obtain ⟨t,g,f,d⟩ := ih y by'
      refine ⟨t,Rat.le_trans v g,?_,?_⟩
      · intro j lj jl
        by_cases s : j ∈ l
        · exact f j lj s
        · have ji := (List.mem_cons.mp jl).resolve_right s
          rw [d j s]
          simp only [y,replaceAt,if_pos ji]
          exact k
      · intro j h
        have ji : j≠i := fun e => h (List.mem_cons.mpr (Or.inl e))
        rw [d j (fun p => h (List.mem_cons.mpr (Or.inr p)))]
        exact if_neg ji
    · obtain ⟨t,g,f,d⟩ := ih w b
      refine ⟨t,g,?_,?_⟩
      · intro j lj jl
        exact f j lj ((List.mem_cons.mp jl).resolve_left (fun e => li (e ▸ lj)))
      · intro j h
        exact d j (fun p => h (List.mem_cons.mpr (Or.inr p)))

variable [Space V]

theorem corners {L : V → Prop} {F : (V → Rat) → Rat} (a : SeparateAffine F)
    (w : V → Rat) (b : ∀ i, L i → 0 ≤ w i ∧ w i ≤ 1) :
    ∃ t : V → Rat, F w ≤ F t ∧ ∀ i, L i → t i=0 ∨ t i=1 := by
  obtain ⟨t,g,f,_⟩ := roundList a Space.points w b
  exact ⟨t,g,fun i h => f i h (Space.complete i)⟩

def multi (L : V → Prop) (f : V → Int) (g : V → V → Int) (w : V → Rat) :=
  rows L (fun i => w i * (f i:Rat)) +
  rows L (fun i => rows L (fun j => w i * w j * (g i j:Rat)))

theorem multiAffine (L : V → Prop) (f : V → Int) (g : V → V → Int)
    (diag : ∀ i, g i i=0) : SeparateAffine (multi L f g) := by
  unfold multi
  refine addAff (sumAff (F:=fun i w => w i * (f i:Rat)) L
    (fun i => linearAff i _)) ?_
  apply sumAff (F:=fun i w => rows L (fun j => w i * w j * (g i j:Rat))) L
  intro i
  apply sumAff (F:=fun j w => w i * w j * (g i j:Rat)) L
  intro j
  exact bilinearAff i j _ (by rintro rfl; simp [diag])

theorem multiCorner (L S : V → Prop) (f : V → Int) (g : V → V → Int)
    (w : V → Rat) (sub : ∀ i, S i → L i) (atL : ∀ i, L i → w i = (I (S i):Rat)) :
    multi L f g w = (onS S f:Rat) + (onS S (fun i => onS S (g i)):Rat) := by
  rw [multi,←qCast,←qCast,qRestrict sub,qRestrict sub]
  have a : rows L (fun i => w i * (f i:Rat)) = rows L (fun i => (I (S i):Rat) * (f i:Rat)) :=
    qEq fun i h => by rw [atL i h]
  rw [a]
  congr 1
  apply qEq
  intro i hi
  rw [←qCast,qRestrict sub,←qMul]
  apply qEq
  intro j hj
  rw [atL i hi,atL j hj,Rat.mul_assoc]

/-- An inequality for every subset extends to arbitrary rational weights in [0,1]
if the diagonal coefficients have been deleted. -/
theorem weighted {L : V → Prop} {f : V → Int} {g : V → V → Int} {s : Int}
    (diag : ∀ i, g i i=0)
    (pay : ∀ S : V → Prop, (∀ x, S x → L x) → onS S f + onS S (fun i => onS S (g i)) ≤ s)
    (w : V → Rat) (bounds : ∀ i, L i → 0 ≤ w i ∧ w i ≤ 1) :
    multi L f g w ≤ (s:Rat) := by
  obtain ⟨t,d,h⟩ := corners (multiAffine L f g diag) w bounds
  let S := fun i => L i ∧ t i=1
  have sub : ∀ i, S i → L i := fun _ p => p.1
  have a (i : V) (li : L i) : t i = (I (S i):Rat) := by
    rcases h i li with e|e <;> simp [S,I,e,li]
  have z := Rat.intCast_le_intCast.mpr (pay S sub)
  rw [Rat.intCast_add] at z
  rw [multiCorner L S f g t sub a] at d
  exact Rat.le_trans d z

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.weighted
