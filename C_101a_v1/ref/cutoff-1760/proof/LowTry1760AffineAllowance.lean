/- Derived from AffineAllowance.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ZeroLoad
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 3800000
set_option maxRecDepth 60000

theorem affineTerms (v : Row) (e : Rat) :
    let b := 1-(v.m+e)/2
    let g := load v e 0 v.p0
    g.base = 1/b ∧
    g.perA = max (tiny0 v/v.a) ((1/v.V-1/b)/(b-v.V)) := by
  have sub (x : Rat) : x-0=x := by grind
  have mx : max (0:Rat) 1=1 := by change (if (0:Rat)≤1 then (1:Rat) else 0)=1; split <;> grind
  have n : ¬(0:Rat)<0 := by grind
  dsimp only [load,tiny0]
  simp only [Rat.zero_mul,n,if_false,if_true,sub,mx]
  exact ⟨trivial,trivial⟩

theorem affineFact {V b D : Rat} (pv : 0 < V) (openV : V < b)
    (price : (1/V-1/b)/(b-V) ≤ D) : 1/b ≤ D*V := by
  have vb : 0 < b-V := by grind
  have bp := ltChain pv openV
  have vb1 : 1/b*b=1 := Rat.div_mul_cancel (by grind)
  have vv1 : 1/V*V=1 := Rat.div_mul_cancel (by grind)
  have h := Rat.mul_le_mul_of_nonneg_right ((divRight vb).mp price) (Rat.le_of_lt pv)
  apply canR vb
  grind

theorem affineHigh {z V b e M m h a D : Rat}
    (pv : 0 < V) (openV : V < b) (wide : V < z)
    (be : b=1-(M+e)/2) (price : (1/V-1/b)/(b-V) ≤ D)
    (pos : 0 ≤ h) (nn : 0 ≤ a) (top : h ≤ m) (bound : m ≤ M)
    (pay : h*(1-e/2-h/2-z) ≤ a) :
    h ≤ z*(1/b*m+D*a) := by
  have bp := ltChain pv openV
  have zp := ltChain pv wide
  have vb := affineFact pv openV price
  have ip : 0 ≤ 1/b := by rw [Rat.div_def,Rat.one_mul];exact Rat.le_of_lt (Rat.inv_pos.mpr bp)
  have dp : 0 ≤ D := by
    apply canR pv
    rw [Rat.zero_mul]
    exact Rat.le_trans ip vb
  have e1 : 1/b*b=1 := Rat.div_mul_cancel (by grind)
  have h1 : 1/b*(b*h) = h := by rw [←Rat.mul_assoc,e1,Rat.one_mul]
  have a1 : h*(b-z) ≤ a := by
    have q := Rat.mul_le_mul_of_nonneg_left (show b-z ≤ 1-e/2-h/2-z by grind) pos
    exact Rat.le_trans q pay
  have a2 := Rat.mul_le_mul_of_nonneg_left a1 ip
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt wide) dp
  have a3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans vb q) nn
  have m1 := Rat.mul_le_mul_of_nonneg_left top (Rat.mul_nonneg (Rat.le_of_lt zp) ip)
  grind

theorem affineLow {v : Row} {e h m z a D : Rat} (g : ZeroGuards v e)
    (p : PrefixData v e h m z a) (short : z ≤ v.V)
    (price : tiny0 v / v.a ≤ D) : h ≤ z*(D*a) := by
  have pa := g.pos
  have pv := ltChain g.w g.V
  have op := g.pV
  have pq := g.pad
  have wv := g.V
  have px : 0 < 1-v.w-v.p0 := by grind
  have cost : tiny0 v ≤ D*v.a := (divRight pa).mp price
  let f := fun z q : Rat => (z+q)/(z*(1-z-q))
  let C := max (f v.w v.p0) (f v.V v.p)
  have top : C ≤ D := by
    apply canR pa
    rw [Rat.mul_comm C]
    exact cost
  have capW := Rat.le_trans (maxBoth (f v.w v.p0) (f v.V v.p)).1 top
  have capV := Rat.le_trans (maxBoth (f v.w v.p0) (f v.V v.p)).2 top
  have h0 := (divRight (Rat.mul_pos g.w px)).mp capW
  have h1 := (divRight (Rat.mul_pos pv op)).mp capV
  have nonnegD : 0 ≤ D := by
    have e0 := g.e0
    have test := g.testV
    have np : e ≤ v.p := by
      apply canR op
      grind
    apply canR (Rat.mul_pos pv op)
    rw [Rat.zero_mul]
    have : 0 ≤ v.V+v.p := by grind
    exact Rat.le_trans this h1
  have cp := Rat.mul_nonneg nonnegD p.lo
  have k := Rat.mul_le_mul_of_nonneg_left h0 p.lo
  have l := Rat.mul_le_mul_of_nonneg_left h1 p.lo
  obtain ⟨t,t0,t1,tz⟩ := qInterp g.V p.wide short
  let d := mix t v.p0 v.p
  have dm : d ≤ v.p := by
    have x := blendLe t0 t1 pq (Rat.le_refl (a:=v.p))
    unfold d mix
    unfold mix at x
    grind
  have sp := sparseChord g.testW g.testV g.pad (Rat.le_of_lt g.V) t0 t1
  rw [tz] at sp
  have s : 0 < 1-z-d := by grind
  have q := p.short short d s sp
  have c := blendCap t0 t1 (Rat.le_of_lt g.V) (show 1-v.V-v.p ≤ 1-v.w-v.p0 by grind)
    cp (show a*(v.w+v.p0) ≤ D*a*v.w*(1-v.w-v.p0) by grind)
      (show a*(v.V+v.p) ≤ D*a*v.V*(1-v.V-v.p) by grind)
  have z0 : a*(z+d) ≤ D*a*z*(1-z-d) := by
    rw [←tz]
    unfold d mix
    unfold mix at c
    grind
  apply canR s
  grind

theorem baseNonneg {v : Row} {e : Rat} (g : ZeroGuards v e) :
    0 ≤ (load v e 0 v.p0).base := by
  rw [(affineTerms v e).1,Rat.div_def,Rat.one_mul]
  exact Rat.le_of_lt (Rat.inv_pos.mpr (ltChain (ltChain g.w g.V) g.below))

theorem prefixAffine {v : Row} {e h m z a : Rat} (g : ZeroGuards v e)
    (p : PrefixData v e h m z a) :
    let H := load v e 0 v.p0
    h ≤ z*(H.base*m+H.perA*a) := by
  intro H
  by_cases short : z ≤ v.V
  · have l : tiny0 v/v.a ≤ H.perA := by
      unfold H
      rw [(affineTerms v e).2]
      exact (maxBoth _ _).1
    have wage := affineLow g p short l
    have pos := Rat.mul_nonneg (Rat.le_trans (Rat.le_of_lt g.w) p.wide)
      (Rat.mul_nonneg (baseNonneg g) (Rat.le_trans p.nn p.top))
    change 0 ≤ z*(H.base*m) at pos
    grind
  · have wide : v.V < z := by grind
    unfold H
    rw [(affineTerms v e).1,(affineTerms v e).2]
    exact affineHigh (ltChain g.w g.V) g.below wide rfl (maxBoth _ _).2
      p.nn p.lo p.top p.bound (p.long wide)

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.prefixAffine
