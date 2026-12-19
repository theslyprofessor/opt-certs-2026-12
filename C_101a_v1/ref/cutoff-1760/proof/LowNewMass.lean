/- Derived from Mass.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewContacts
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

/-- Twice the number of nonedges. -/
def debt (G : Graph V) (W : V → Prop) := size W * size W - vol G W

theorem debtLow (h : Frame G P r) (W : V → Prop) :
    2*(r-1)*(size W-r) ≤ debt G W := by
  have := h.localBound W
  unfold debt;omega

theorem debtHigh (G : Graph V) (W : V → Prop) :
    debt G W ≤ size W*size W := by
  have v : 0 ≤ vol G W := nonneg fun x => Int.mul_nonneg (nn _) (dn _ _ _)
  unfold debt;omega

theorem splitMissing (G : Graph V) (W : V → Prop) (x : V) :
    size W = deg G W x + size (misses G W x) := by
  rw [degSize];apply cutSize
  intro y;by_cases p : G.adj x y <;> simp [I,misses,p]

theorem missCut (c : ∀ v, I (W v) = I (A v) + I (B v)) (G : Graph V) (x : V) :
    size (misses G W x) = size (misses G A x) + size (misses G B x) := by
  have p := splitMissing G W x
  rw [cutSize c,degCut G c] at p
  have := splitMissing G A x
  have := splitMissing G B x
  omega

theorem debtSum (G : Graph V) (W : V → Prop) :
    debt G W = onS W (fun x => size (misses G W x)) := by
  have p : onS W (fun _ => size W) =
      onS W (fun x => deg G W x + size (misses G W x)) := onEq fun x _ => splitMissing G W x
  rw [onConst,onAdd] at p
  unfold debt vol;omega

theorem debtCut (c : ∀ v, I (W v) = I (A v) + I (B v)) (G : Graph V) :
    debt G W = debt G A + 2*onS B (fun x => size (misses G A x)) + debt G B := by
  have p : onS B (fun _ => size A) =
       onS B (fun x => deg G A x + size (misses G A x)) := onEq fun x _ => splitMissing G A x
  rw [onConst,onAdd,cross] at p
  have q : onS A (deg G W) = vol G A + onS A (deg G B) := by
    unfold vol;rw [←onAdd];exact onEq (fun x _ => degCut G c x)
  unfold debt;rw [volCut G c,q,cutSize c]
  grind

theorem debtUpper (c : ∀ v, I (W v) = I (A v) + I (B v)) {d t : Int} (hd : 0≤d)
    (u : ∀ x, B x → d*size (misses G A x) ≤ t) :
    d*debt G W ≤ d*debt G A + 2*t*size B + d*size B*size B := by
  have z : onS B (fun x => d*size (misses G A x)) ≤ onS B (fun _ => t) := onMono u
  rw [onMul,onConst] at z
  have l := Int.mul_le_mul_of_nonneg_left (debtHigh G B) hd
  rw [debtCut c]
  grind

theorem paidBy (c : ∀ v, I (W v) = I (A v) + I (B v)) (q : clique G A)
    {d t : Int} (hd : 0≤d) (u : ∀ x, B x → d*size (misses G W x) ≤ t) :
    d*debt G W ≤ 2*t*size B := by
  have l : onS B (fun x => d*size (misses G W x)) ≤ onS B (fun _ => t) := onMono u
  have e : onS B (fun x => size (misses G W x)) =
      onS B (fun x => size (misses G A x) + size (misses G B x)) :=
    onEq fun x _ => missCut c G x
  rw [onMul,onConst,e,onAdd,←debtSum] at l
  have p : 0 ≤ debt G B := by
    rw [debtSum]
    exact nonneg fun x => Int.mul_nonneg (nn _) (sz _)
  have z := Int.mul_nonneg hd p
  have a : debt G A = 0 := by rw [debt,cliqueVol q,Int.sub_self]
  rw [debtCut c,a];grind

theorem trimSet {k : Int} (lo : 0 ≤ k) (hi : k ≤ size W) :
    ∃ B, (∀ x, B x → W x) ∧ size B = k := by
  have t : size (fun _ : V => False) = 0 := by simp [size,I,const]
  obtain ⟨B,⟨u,w⟩,big⟩ := maximize
     (fun B => (∀ x, B x → W x) ∧ size B ≤ k) size k
     (fun _ h => h.2) ⟨fun _ => False,by simp,by omega⟩
  refine ⟨B,u,?_⟩
  apply Classical.byContradiction;intro q
  have back (x : V) (p : W x) : B x := by
    apply Classical.byContradiction;intro e
    have := addPoint B x e
    have z := big (fun y => B y ∨ y=x)
      ⟨fun y a => a.elim (u y) (fun c => c.symm ▸ p),by omega⟩
    omega
  have := sizeMono back
  omega
end FixGraph.Front
