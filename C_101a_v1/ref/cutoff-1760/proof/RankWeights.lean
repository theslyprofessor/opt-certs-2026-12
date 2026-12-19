import RankRows

/-! Pointwise multiplicities for the rational endpoint payment argument.
    The types D and P are arbitrary symmetric relations, counted in both
    orientations. The prices q in this file are per orientation. -/
noncomputable section
open Classical FixGraph FixGraph.Front.Replacement
namespace Private617.Rank
set_option maxHeartbeats 3400000
variable {V : Type} [Space V]

structure Incidence (A : Charges V) (U L : V → Prop) (π : V → V) (j : V) : Prop where
  symm : ∀ i, U i → ∀ x y, A i j x y → A i j y x
  row : ∀ i, U i → ∀ x y, A i j x y → L x ∧ π x = i

def load (A : Charges V) (j : V) (a : V → Rat) (i x : V) : Rat :=
  a i*(n A i j x:Rat)

def credited (A : Charges V) (U : V → Prop) (j : V) (q : V → Rat) :=
  rows U (fun i => q i*(N A i j:Rat))

private theorem npos (A : Charges V) (i j x : V) : 0 ≤ (n A i j x:Rat) := by
  simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr
    (show 0 ≤ n A i j x from sz _)

private theorem Npos (A : Charges V) (i j : V) : 0 ≤ (N A i j:Rat) := by
  rw [←totalN]
  exact qNonneg fun x _ => npos A i j x

theorem creditNonneg {U : V → Prop} (A : Charges V) (j : V) {q : V → Rat}
    (positive : ∀ i, U i → 0 ≤ q i) : 0 ≤ credited A U j q :=
  qNonneg fun i h => Rat.mul_nonneg (positive i h) (Npos A i j)

theorem weightTotal {A : Charges V} {U L : V → Prop} {π : V → V} {j : V}
    (inc : Incidence A U L π j) {a q : V → Rat} {e : Rat}
    (cap : ∀ i, U i → e*a i ≤ 2*q i) :
    rows L (fun x => rows U (fun i => load A j a i x) * e) ≤
      2*credited A U j q := by
  unfold credited
  rw [qRight,rowsSwap,←qRight,←qMul]
  apply qMono
  intro i hi
  have sub := fun x y p => (inc.row i hi x y p).1
  have w := extendCounts A i j L sub (fun _ => (1:Rat))
  simp only [Rat.mul_one,totalN] at w
  unfold load
  rw [qMul,w]
  have b := Rat.mul_le_mul_of_nonneg_right (cap i hi) (Npos A i j)
  grind

theorem weightGain {A : Charges V} {U L : V → Prop} {π : V → V} {j : V}
    (inc : Incidence A U L π j) {a q g f : V → Rat} {τ : Rat}
    (pa : ∀ i, U i → 0 ≤ a i)
    (pay : ∀ i, U i → 2*τ*q i ≤ a i*g i)
    (gain : ∀ i, U i → ∀ x y, A i j x y → 2*g i ≤ f x+f y) :
    2*τ*credited A U j q ≤ rows L (fun x => rows U (fun i => load A j a i x)*f x) := by
  unfold credited
  have p : rows L (fun x => rows U (fun i => load A j a i x)*f x) =
      rows U (fun i => rows L (fun x => load A j a i x*f x)) := by
    rw [rowsSwap]
    apply qEq
    intro x _
    rw [qRight]
  rw [p,←qMul]
  apply qMono
  intro i hi
  have g' := incidentGain A i j L (inc.symm i hi)
    (fun x y h => (inc.row i hi x y h).1) (gain i hi)
  have u := Rat.mul_le_mul_of_nonneg_left g' (pa i hi)
  have b := Rat.mul_le_mul_of_nonneg_right (pay i hi) (Npos A i j)
  simp only [load,Rat.mul_assoc (a i),qMul]
  grind

theorem unitCapacity {D P : Charges V} {U L : V → Prop} {π : V → V} {j : V}
    (id : Incidence D U L π j) (ip : Incidence P U L π j)
    {a b : V → Rat}
    (ad : ∀ i, U i → 0 ≤ a i) (ap : ∀ i, U i → 0 ≤ b i)
    (limits : ∀ i, U i → ∀ x, L x → π x = i →
      a i*(n D i j x:Rat)+b i*(n P i j x:Rat) ≤ 1)
    (x : V) (hx : L x) :
    0 ≤ rows U (fun i => load D j a i x)+rows U (fun i => load P j b i x) ∧
    rows U (fun i => load D j a i x)+rows U (fun i => load P j b i x) ≤ 1 := by
  rw [←qAdd]
  constructor
  · apply qNonneg
    intro i hi
    have d := Rat.mul_nonneg (ad i hi) (npos D i j x)
    have p := Rat.mul_nonneg (ap i hi) (npos P i j x)
    unfold load
    grind
  have h : rows U (fun i => load D j a i x + load P j b i x) ≤
      rows U (fun i => (I (i=π x):Rat)) := by
    apply qMono
    intro i hi
    by_cases v : π x=i
    · rw [pos v.symm,Rat.intCast_ofNat]
      exact limits i hi x hx v
    have d := nZero (A:=D) (i:=i) (j:=j) (x:=x) (fun y k => v (id.row i hi x y k).2)
    have p := nZero (A:=P) (i:=i) (j:=j) (x:=x) (fun y k => v (ip.row i hi x y k).2)
    simp only [load,d,p,neg (Ne.symm v),Rat.intCast_ofNat]
    grind
  rw [qCast,onI] at h
  have t := sizeMono (P:=fun i => U i ∧ i=π x) (Q:=fun i => i=π x) (fun _ hi => hi.2)
  have one : size (fun i => i=π x) = 1 := sing (π x)
  rw [one] at t
  have u := Rat.intCast_le_intCast.mpr t
  rw [Rat.intCast_ofNat] at u
  exact Rat.le_trans h u

/-- All pair counts are counts of ordered pairs. For sender i with
    denominator βᵢ, choose qᵢ=e²/(2βᵢ), aᵢ=e(t-o)/(βᵢ(tᵢ-o)),
    bᵢ=e(t-o)/(βᵢ(T-o)), and gᵢ=e(tᵢ-o), hᵢ=e(T-o). -/
theorem weightedEnvelope {D P : Charges V} {U L : V → Prop} {π : V → V} {j : V}
    (id : Incidence D U L π j) (ip : Incidence P U L π j)
    {a b q g h f : V → Rat} {e s τ : Rat}
    (quota : ∀ S : V → Prop, (∀ x, S x → L x) →
      2*rows S f ≤ 2*s + (size S:Rat)*e*((size S:Rat)*e-e))
    (pe : 0 ≤ e)
    (ad : ∀ i, U i → 0 ≤ a i) (ap : ∀ i, U i → 0 ≤ b i)
    (limits : ∀ i, U i → ∀ x, L x → π x = i →
      a i*(n D i j x:Rat)+b i*(n P i j x:Rat) ≤ 1)
    (cd : ∀ i, U i → e*a i ≤ 2*q i) (cp : ∀ i, U i → e*b i ≤ 2*q i)
    (pd : ∀ i, U i → 2*τ*q i ≤ a i*g i)
    (pp : ∀ i, U i → 2*τ*q i ≤ b i*h i)
    (gd : ∀ i, U i → ∀ x y, D i j x y → 2*g i ≤ f x+f y)
    (gp : ∀ i, U i → ∀ x y, P i j x y → 2*h i ≤ f x+f y) :
    Envelope τ (credited D U j q+credited P U j q) s := by
  apply rowsEnvelope quota (unitCapacity id ip ad ap limits) pe
  · simp only [Rat.add_mul,qAdd]
    have d := weightTotal id cd
    have p := weightTotal ip cp
    grind
  · simp only [Rat.add_mul,qAdd]
    have d := weightGain id ad pd gd
    have p := weightGain ip ap pp gp
    grind

end Private617.Rank
#print axioms Private617.Rank.weightedEnvelope
#print axioms Private617.Rank.creditNonneg
