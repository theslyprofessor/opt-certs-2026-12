import Sweep
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {r : Int}

variable {V : Type} [Space V]

/-- Total number of incidences with selected pivots above single coverage. -/
def over (G : Graph V) (W P : V → Prop) : Int :=
  onS W (fun x => deg G P x - 1)

theorem overEq (G : Graph V) (W P : V → Prop) :
    over G W P = onS P (deg G W) - size W := by
  unfold over
  rw [onSub,onConst,Int.mul_one]
  unfold deg
  rw [onSwap]
  congr 1
  apply onEq;intro y _;apply onEq;intro x _
  rw [show G.adj x y ↔ G.adj y x from ⟨G.sym,G.sym⟩]

theorem overNN (G : Graph V) (W P : V → Prop) (w : Best G W P) : 0≤over G W P := by
  have h (x : V) (p : W x) : 0 ≤ deg G P x - 1 := by
    obtain ⟨y,v,t⟩ := bestCovers w p
    have g : I (P y ∧ G.adj x y) ≤ deg G P x := by
      rw [degSize];exact single (fun i => nn (P i ∧ G.adj x i)) y
    rw [pos ⟨v,t⟩] at g
    omega
  have z := onMono h
  rw [onConst,Int.mul_zero] at z
  exact z

/-- Applies to the enlarged graph on the residual vertex set. No choice of
initial pivots occurs here. Even an independent set of maximum size breaking
ties by least full degree sum on W obeys the bound. -/
theorem fullDegree (G : Graph V) (W : V → Prop) (k : Int) (hr : 1 ≤ r)
    (a : cap G W k) (e : Int) (defn : e=vol G W + k*r*r - 2*r*size W)
    (low : e < r*r) :
    ∃ P, Best G W P ∧ size P=k ∧ Fits r e (over G W P) ∧
      (10*e < 3*r*r → 10*r*r*r*over G W P ≤ 10*r*r*e + 3*e*e) := by
  obtain ⟨A,u,t⟩ := sweep G W r hr (size W).toNat W (fun _ h => h) (by omega)
  have n := a _ u.inside u.sep
  unfold vol at defn
  have full : size A=k := by
    have pos := t.1
    apply Classical.byContradiction;intro d
    have h := Int.mul_nonneg (show 0≤k-size A-1 by omega)
      (Int.mul_nonneg (show 0≤r by omega) (show 0≤r by omega))
    grind
  rw [full,←defn] at t
  obtain ⟨P,w⟩ := existsBest G W
  have s : size P=k := by
    have := w.largest A u
    have := a P w.inside w.sep
    omega
  have z := w.lightest A u (full.trans s.symm)
  have vz : over G W P ≤ onS A (deg G W)-size W := by rw [overEq];omega
  obtain ⟨d,b,l⟩ := t
  obtain ⟨f,g⟩ := l low
  have y : Fits r e (over G W P) := by
    refine ⟨d,overNN _ _ _ w,fun _ => ⟨by omega,?_⟩⟩
    have h := Int.mul_nonneg (show 0≤onS A (deg G W) - size W - over G W P by omega)
      (show 0≤4*r - (onS A (deg G W)-size W) - over G W P by omega)
    grind
  exact ⟨P,w,s,y,y.refinePrice⟩
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.fullDegree
