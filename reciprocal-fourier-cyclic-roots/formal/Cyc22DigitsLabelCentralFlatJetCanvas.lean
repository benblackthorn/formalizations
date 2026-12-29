module

public import Cyc22DigitsLabelCentralFlatJetIncidence

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Integer triple assigned to each field residue. -/
abbrev Trace := F → Vec ℤ
/-- Complex embedding of the three integer coordinates. -/
abbrev embed3 (x : Vec ℤ) : Vec ℂ := fun i => (x i : ℂ)
/-- Simultaneous vanishing of the three vector entries. -/
abbrev flat3 (x : Vec ℤ) := x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0
/-- Equality of the embedded integer trace and the signed point vector. -/
abbrev Honest (y : Labels) (k : Trace) := ∀ r : F, embed3 (k r) = point y r
/-- Integer triple with every coordinate one. -/
abbrev zOnes : Vec ℤ := fun _ => 1
/-- Integer coordinate vector at a selected slot. -/
abbrev zSlot (i : Fin 3) : Vec ℤ := fun j => if i = j then 1 else 0

theorem embed_flat (x : Vec ℤ) : embed3 x = 0 ↔ flat3 x := by
  constructor
  · intro he
    have hz (i : Fin 3) : x i = 0 := by
      have hi : (x i : ℂ) = 0 := congrFun he i
      exact Int.cast_eq_zero.mp hi
    exact ⟨hz 0,hz 1,hz 2⟩
  · rintro ⟨a,b,c⟩
    funext i
    fin_cases i <;> simp [embed3,a,b,c]

theorem embed_ones : embed3 zOnes = ones := by funext i; simp [embed3,zOnes,ones]

theorem embed_slot (i : Fin 3) : embed3 (zSlot i) = basisSlot i := by
  funext j
  by_cases h : i = j <;> simp [embed3,basisSlot,zSlot,h]

theorem embed_minus (x y : Vec ℤ) : embed3 (x-y) = embed3 x - embed3 y := by
  funext i
  simp only [embed3,Pi.sub_apply,Int.cast_sub]

theorem embed_axle (x y : Vec ℤ) : embed3 (axle x y) = axle (embed3 x) (embed3 y) := by
  funext i
  fin_cases i <;> simp [embed3,axle]

theorem embed_act (x y : Vec ℤ) : ((act x y : ℤ) : ℂ) = act (embed3 x) (embed3 y) := by
  simp only [act,embed3,Int.cast_add,Int.cast_mul]

/-- Cross product of the all-ones vector and an integer trace. -/
abbrev zNormal (k : Trace) (r : F) := axle zOnes (k r)
/-- Difference of two integer trace vectors. -/
abbrev zRay (k : Trace) (r s : F) := k s - k r

variable {y : Labels} {k : Trace}

theorem Honest.direction (hk : Honest y k) (r : F) :
    embed3 (zNormal k r) = normal y r := by
  rw [zNormal,embed_axle,embed_ones,hk r]

theorem Honest.line (hk : Honest y k) (r s : F) :
    embed3 (zRay k r s) = ray y r s := by
  rw [zRay,embed_minus,hk s,hk r]

theorem Honest.matching (hk : Honest y k) (r s : F) :
    br (ray y r s) (point y r) ones = 0 ↔ act (k s) (zNormal k r) = 0 := by
  rw [ray_sign,neg_eq_zero,← normal_read,← hk s,← hk.direction r,← embed_act,Int.cast_eq_zero]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
