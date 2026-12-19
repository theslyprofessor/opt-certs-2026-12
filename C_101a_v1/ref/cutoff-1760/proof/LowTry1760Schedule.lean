/- Derived from Bound1900.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Block0
import LowTry1760Block1
import LowTry1760Block2
import LowTry1760Block3
import LowTry1760Block4
import LowTry1760Block5
import LowTry1760Block6
import LowTry1760Block7
import LowTry1760Block8
import LowTry1760Block9
import LowTry1760Block10
import LowTry1760Block11
import LowTry1760Block12
import LowTry1760Block13
import LowTry1760Block14
import LowTry1760Block15
import LowTry1760Block16
import LowTry1760Block17
import LowTry1760Block18
import LowTry1760Block19
import LowTry1760Block20
import LowTry1760Block21
import LowTry1760Block22
import LowTry1760Block23
import LowTry1760Block24
import LowTry1760Block25
import LowTry1760Block26
import LowTry1760Block27
import LowTry1760Block28
import LowTry1760Block29
import LowTry1760Block30
import LowTry1760Block31
import LowTry1760Block32
import LowTry1760Block33
import LowTry1760Block34
import LowTry1760Block35
import LowTry1760Block36
import LowTry1760Block37
import LowTry1760Block38
import LowTry1760Block39
namespace Proof1760
open Private617
set_option maxRecDepth 60000
set_option maxHeartbeats 320000000
theorem rankApplies {T d : Nat → Rat} (h : Profile T d) (base : T 3 < (583/1000))
    (reduce : 36/1000 < d 3 → T 3 < 564/1000) :
    Applies 1760 T d schedule := by
  apply Classical.byContradiction
  intro no
  have large : p0.a < d p0.n := by
    apply Rat.not_le.mp
    intro small
    exact no ⟨3,input0,p0,(g0.tail),by simpa only [show p0 :: g0.tail = g0 from rfl] using (show g0 ∈ schedule by simp [schedule]),base,small,group0⟩
  have chain : ∀ x y z : Rat, x < y → y < z → x < z := by
    clear no
    intro x y z l hxy
    exact Rat.not_le.mp (fun rev => Rat.not_le.mpr l (Rat.le_trans (Rat.le_of_lt hxy) rev))
  have t0 := reduce (chain _ p0.a _ (by decide +kernel) large)
  have t1 : T 4 < input1 := by
    exact advance h no group0 (by simp [schedule, g0])
      base t0 (by decide +kernel) (by decide +kernel) input1 (by decide +kernel)
  have t2 : T 5 < input2 := by
    exact advance h no group1 (by simp [schedule, g1])
      t1 t0 (by decide +kernel) (by decide +kernel) input2 (by decide +kernel)
  have t3 : T 6 < input3 := by
    exact advance h no group2 (by simp [schedule, g2])
      t2 t0 (by decide +kernel) (by decide +kernel) input3 (by decide +kernel)
  have t4 : T 7 < input4 := by
    exact advance h no group3 (by simp [schedule, g3])
      t3 t0 (by decide +kernel) (by decide +kernel) input4 (by decide +kernel)
  have t5 : T 8 < input5 := by
    exact advance h no group4 (by simp [schedule, g4])
      t4 t0 (by decide +kernel) (by decide +kernel) input5 (by decide +kernel)
  have t6 : T 9 < input6 := by
    exact advance h no group5 (by simp [schedule, g5])
      t5 t0 (by decide +kernel) (by decide +kernel) input6 (by decide +kernel)
  have t7 : T 10 < input7 := by
    exact advance h no group6 (by simp [schedule, g6])
      t6 t0 (by decide +kernel) (by decide +kernel) input7 (by decide +kernel)
  have t8 : T 11 < input8 := by
    exact advance h no group7 (by simp [schedule, g7])
      t7 t0 (by decide +kernel) (by decide +kernel) input8 (by decide +kernel)
  have t9 : T 12 < input9 := by
    exact advance h no group8 (by simp [schedule, g8])
      t8 t0 (by decide +kernel) (by decide +kernel) input9 (by decide +kernel)
  have t10 : T 12 < input10 := by
    exact advance h no group9 (by simp [schedule, g9])
      t9 t0 (by decide +kernel) (by decide +kernel) input10 (by decide +kernel)
  have t11 : T 12 < input11 := by
    exact advance h no group10 (by simp [schedule, g10])
      t10 t0 (by decide +kernel) (by decide +kernel) input11 (by decide +kernel)
  have t12 : T 12 < input12 := by
    exact advance h no group11 (by simp [schedule, g11])
      t11 t0 (by decide +kernel) (by decide +kernel) input12 (by decide +kernel)
  have t13 : T 12 < input13 := by
    exact advance h no group12 (by simp [schedule, g12])
      t12 t0 (by decide +kernel) (by decide +kernel) input13 (by decide +kernel)
  have t14 : T 12 < input14 := by
    exact advance h no group13 (by simp [schedule, g13])
      t13 t0 (by decide +kernel) (by decide +kernel) input14 (by decide +kernel)
  have t15 : T 12 < input15 := by
    exact advance h no group14 (by simp [schedule, g14])
      t14 t0 (by decide +kernel) (by decide +kernel) input15 (by decide +kernel)
  have t16 : T 12 < input16 := by
    exact advance h no group15 (by simp [schedule, g15])
      t15 t0 (by decide +kernel) (by decide +kernel) input16 (by decide +kernel)
  have t17 : T 12 < input17 := by
    exact advance h no group16 (by simp [schedule, g16])
      t16 t0 (by decide +kernel) (by decide +kernel) input17 (by decide +kernel)
  have t18 : T 12 < input18 := by
    exact advance h no group17 (by simp [schedule, g17])
      t17 t0 (by decide +kernel) (by decide +kernel) input18 (by decide +kernel)
  have t19 : T 12 < input19 := by
    exact advance h no group18 (by simp [schedule, g18])
      t18 t0 (by decide +kernel) (by decide +kernel) input19 (by decide +kernel)
  have t20 : T 12 < input20 := by
    exact advance h no group19 (by simp [schedule, g19])
      t19 t0 (by decide +kernel) (by decide +kernel) input20 (by decide +kernel)
  have t21 : T 12 < input21 := by
    exact advance h no group20 (by simp [schedule, g20])
      t20 t0 (by decide +kernel) (by decide +kernel) input21 (by decide +kernel)
  have t22 : T 12 < input22 := by
    exact advance h no group21 (by simp [schedule, g21])
      t21 t0 (by decide +kernel) (by decide +kernel) input22 (by decide +kernel)
  have t23 : T 12 < input23 := by
    exact advance h no group22 (by simp [schedule, g22])
      t22 t0 (by decide +kernel) (by decide +kernel) input23 (by decide +kernel)
  have t24 : T 12 < input24 := by
    exact advance h no group23 (by simp [schedule, g23])
      t23 t0 (by decide +kernel) (by decide +kernel) input24 (by decide +kernel)
  have t25 : T 12 < input25 := by
    exact advance h no group24 (by simp [schedule, g24])
      t24 t0 (by decide +kernel) (by decide +kernel) input25 (by decide +kernel)
  have t26 : T 12 < input26 := by
    exact advance h no group25 (by simp [schedule, g25])
      t25 t0 (by decide +kernel) (by decide +kernel) input26 (by decide +kernel)
  have t27 : T 12 < input27 := by
    exact advance h no group26 (by simp [schedule, g26])
      t26 t0 (by decide +kernel) (by decide +kernel) input27 (by decide +kernel)
  have t28 : T 12 < input28 := by
    exact advance h no group27 (by simp [schedule, g27])
      t27 t0 (by decide +kernel) (by decide +kernel) input28 (by decide +kernel)
  have t29 : T 12 < input29 := by
    exact advance h no group28 (by simp [schedule, g28])
      t28 t0 (by decide +kernel) (by decide +kernel) input29 (by decide +kernel)
  have t30 : T 12 < input30 := by
    exact advance h no group29 (by simp [schedule, g29])
      t29 t0 (by decide +kernel) (by decide +kernel) input30 (by decide +kernel)
  have t31 : T 13 < input31 := by
    exact advance h no group30 (by simp [schedule, g30])
      t30 t0 (by decide +kernel) (by decide +kernel) input31 (by decide +kernel)
  have t32 : T 13 < input32 := by
    exact advance h no group31 (by simp [schedule, g31])
      t31 t0 (by decide +kernel) (by decide +kernel) input32 (by decide +kernel)
  have t33 : T 13 < input33 := by
    exact advance h no group32 (by simp [schedule, g32])
      t32 t0 (by decide +kernel) (by decide +kernel) input33 (by decide +kernel)
  have t34 : T 13 < input34 := by
    exact advance h no group33 (by simp [schedule, g33])
      t33 t0 (by decide +kernel) (by decide +kernel) input34 (by decide +kernel)
  have t35 : T 13 < input35 := by
    exact advance h no group34 (by simp [schedule, g34])
      t34 t0 (by decide +kernel) (by decide +kernel) input35 (by decide +kernel)
  have t36 : T 13 < input36 := by
    exact advance h no group35 (by simp [schedule, g35])
      t35 t0 (by decide +kernel) (by decide +kernel) input36 (by decide +kernel)
  have t37 : T 13 < input37 := by
    exact advance h no group36 (by simp [schedule, g36])
      t36 t0 (by decide +kernel) (by decide +kernel) input37 (by decide +kernel)
  have t38 : T 13 < input38 := by
    exact advance h no group37 (by simp [schedule, g37])
      t37 t0 (by decide +kernel) (by decide +kernel) input38 (by decide +kernel)
  have t39 : T 13 < input39 := by
    exact advance h no group38 (by simp [schedule, g38])
      t38 t0 (by decide +kernel) (by decide +kernel) input39 (by decide +kernel)
  have t40 : T 14 < input40 := by
    exact advance h no group39 (by simp [schedule, g39])
      t39 t0 (by decide +kernel) (by decide +kernel) input40 (by decide +kernel)
  have fin : input40 < 0 := by decide +kernel
  exact (Rat.not_lt.mpr (Rat.le_trans (Rat.le_of_lt fin) (h.nn 14))) t40
#print axioms rankApplies
end Proof1760
