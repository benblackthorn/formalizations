module

public import Cyc22BandSevenMajorityFivePacked
public import Cyc22BandEight64FullSignedScale

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount)
open BandEight.NoHole64.FullSigned (mount_comp)

/-- Entry zero of each inverse row is unused. All ten nonzero slopes
are checked, including the two signs of a stabilized column shape. -/
private def inverse : Fin 30 → Fin 11 → Fin 260 :=
  ![![0,20,4,9,68,64,14,18,49,42,74],
    ![0,23,7,11,71,67,15,19,51,43,75],
    ![0,98,83,87,149,143,89,92,128,121,156],
    ![0,16,8,72,13,6,40,65,22,50,70],
    ![0,12,21,17,5,48,10,41,69,73,66],
    ![0,157,123,130,93,88,145,148,86,82,96],
    ![0,144,155,150,122,85,129,84,91,97,90],
    ![0,180,193,185,191,192,184,194,183,188,199],
    ![0,0,56,32,45,54,29,62,27,39,79],
    ![0,154,116,102,104,136,137,105,99,118,151],
    ![0,147,114,125,142,94,95,141,124,113,146],
    ![0,197,186,189,195,182,181,196,190,187,198],
    ![0,44,24,2,53,37,58,30,77,35,63],
    ![0,135,152,106,115,101,100,117,103,153,138],
    ![0,36,60,52,33,3,76,26,31,47,59],
    ![0,28,1,61,57,25,34,38,46,78,55],
    ![0,139,112,158,109,134,119,132,80,108,127],
    ![0,210,206,207,214,212,211,213,208,205,209],
    ![0,245,241,242,249,247,246,248,243,240,244],
    ![0,167,166,170,160,171,176,179,173,172,165],
    ![0,161,174,168,177,164,163,178,169,175,162],
    ![0,159,120,107,140,110,131,126,111,133,81],
    ![0,204,202,200,201,203,203,201,200,202,204],
    ![0,219,217,215,216,218,218,216,215,217,219],
    ![0,224,222,220,221,223,223,221,220,222,224],
    ![0,229,227,225,226,228,228,226,225,227,229],
    ![0,234,232,230,231,233,233,231,230,232,234],
    ![0,239,237,235,236,238,238,236,235,237,239],
    ![0,254,252,250,251,253,253,251,250,252,254],
    ![0,259,257,255,256,258,258,256,255,257,259]]

private def check (l : Fin 30) (j : Fin 11) : Prop :=
  let d := (j.val : K)
  let i := inverse l j
  d ≠ 0 → label i = l ∧
    posLayer i = mount 0 d (left (address l).1) ∧
    negLayer i = mount 0 d (right (address l).1)

private instance check_dec (l : Fin 30) (j : Fin 11) : Decidable (check l j) := by
  unfold check
  infer_instance

private theorem verified00 : ∀ j, check 0 j := by decide
private theorem verified01 : ∀ j, check 1 j := by decide
private theorem verified02 : ∀ j, check 2 j := by decide
private theorem verified03 : ∀ j, check 3 j := by decide
private theorem verified04 : ∀ j, check 4 j := by decide
private theorem verified05 : ∀ j, check 5 j := by decide
private theorem verified06 : ∀ j, check 6 j := by decide
private theorem verified07 : ∀ j, check 7 j := by decide
private theorem verified08 : ∀ j, check 8 j := by decide
private theorem verified09 : ∀ j, check 9 j := by decide
private theorem verified10 : ∀ j, check 10 j := by decide
private theorem verified11 : ∀ j, check 11 j := by decide
private theorem verified12 : ∀ j, check 12 j := by decide
private theorem verified13 : ∀ j, check 13 j := by decide
private theorem verified14 : ∀ j, check 14 j := by decide
private theorem verified15 : ∀ j, check 15 j := by decide
private theorem verified16 : ∀ j, check 16 j := by decide
private theorem verified17 : ∀ j, check 17 j := by decide
private theorem verified18 : ∀ j, check 18 j := by decide
private theorem verified19 : ∀ j, check 19 j := by decide
private theorem verified20 : ∀ j, check 20 j := by decide
private theorem verified21 : ∀ j, check 21 j := by decide
private theorem verified22 : ∀ j, check 22 j := by decide
private theorem verified23 : ∀ j, check 23 j := by decide
private theorem verified24 : ∀ j, check 24 j := by decide
private theorem verified25 : ∀ j, check 25 j := by decide
private theorem verified26 : ∀ j, check 26 j := by decide
private theorem verified27 : ∀ j, check 27 j := by decide
private theorem verified28 : ∀ j, check 28 j := by decide
private theorem verified29 : ∀ j, check 29 j := by decide

private theorem verified (l : Fin 30) : ∀ j, check l j := by
  fin_cases l
  · exact verified00
  · exact verified01
  · exact verified02
  · exact verified03
  · exact verified04
  · exact verified05
  · exact verified06
  · exact verified07
  · exact verified08
  · exact verified09
  · exact verified10
  · exact verified11
  · exact verified12
  · exact verified13
  · exact verified14
  · exact verified15
  · exact verified16
  · exact verified17
  · exact verified18
  · exact verified19
  · exact verified20
  · exact verified21
  · exact verified22
  · exact verified23
  · exact verified24
  · exact verified25
  · exact verified26
  · exact verified27
  · exact verified28
  · exact verified29

/-- The original address, including the row label, stays fixed. The
physical column bit and common center are not changed by the lift. -/
theorem lift_covers (l : Fin 30) (c d : K) (hd : d ≠ 0) :
    ∃ i : Fin 260, label i = l ∧
      mount c (slope i) (left (cid i)) = mount c d (left (address l).1) ∧
      mount c (slope i) (right (cid i)) = mount c d (right (address l).1) := by
  let j : Fin 11 := ⟨d.val,d.val_lt⟩
  let i := inverse l j
  have test := verified l j
  change (d.val : K) ≠ 0 → label i = l ∧
    posLayer i = mount 0 (d.val : K) (left (address l).1) ∧
    negLayer i = mount 0 (d.val : K) (right (address l).1) at test
  rw [ZMod.natCast_zmod_val] at test
  obtain ⟨eq,hp,hn⟩ := test hd
  have p := congrArg (mount c 1) hp
  have n := congrArg (mount c 1) hn
  simp only [posLayer,negLayer,mount_comp,one_mul] at p n
  exact ⟨i,eq,p,n⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
