module

public import Cyc22DigitsLabelCentralFlatQuadCharge

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

/-- Three sign differences relative to the distinguished quartet entry. -/
abbrev slit (y : Quartet) (x : F) : Vec ℤ :=
  fun i => intTone (y.2 i-x) - intTone (y.1-x)
/-- Sites whose slit has flat axle with the reference slit. -/
abbrev radial (y : Quartet) (u : F) : Keys :=
  Finset.univ.filter fun x => flat3 (axle (slit y u) (slit y x))
/-- Sites where the bracket with the two reference slits vanishes. -/
abbrev sheet (y : Quartet) (u v : F) : Keys :=
  Finset.univ.filter fun x => br (slit y u) (slit y v) (slit y x) = 0

theorem radial_mem {u x : F} : x ∈ radial y u ↔ flat3 (axle (slit y u) (slit y x)) := by
  simp only [radial,Finset.mem_filter,Finset.mem_univ,true_and]

theorem sheet_mem {u v x : F} :
    x ∈ sheet y u v ↔ br (slit y u) (slit y v) (slit y x) = 0 := by
  simp only [sheet,Finset.mem_filter,Finset.mem_univ,true_and]

theorem shifted_row (r a : F) (y : Quartet) (z : Four ℂ) (x : F) :
    row4 (shift4 r a y) z (changeKey r a x) =
      sign a * (sign (y.1-x)*total4 z + act (embed3 (slit y x)) z.2) := by
  simp only [row4,point,changeThree,sign_shift,total4,ones,act,embed3,
    slit,Int.cast_sub,intTone_cast]
  ring

theorem tail_live (hz : z ≠ 0) (h₀ : total4 z = 0) : z.2 ≠ 0 := by
  intro he
  have hf : z.1 = 0 := by
    rw [total4,he,act_vanish,add_zero] at h₀
    exact h₀
  exact hz (Prod.ext hf he)

theorem integer_plane {A B C : Vec ℤ} {b : Vec ℂ} (hb : b ≠ 0)
    (hA : act (embed3 A) b = 0) (hB : act (embed3 B) b = 0)
    (hC : act (embed3 C) b = 0) : br A B C = 0 := by
  have he : ((br A B C : ℤ) : ℂ) = br (embed3 A) (embed3 B) (embed3 C) := by
    simp only [br,embed3,Int.cast_add,Int.cast_sub,Int.cast_mul]
  exact Int.cast_eq_zero.mp (he.trans (three_zero hb hA hB hC))

open C22Digits.Center (sign_ne scale_ne)

theorem plane_cut (ha : a ≠ 0) {r : F} (p : Quiet4 q d (shift4 r a y) T z)
    (h₀ : total4 z = 0) {x : F} (hx : changeKey r a x ∈ T) :
    act (embed3 (slit y x)) z.2 = 0 := by
  have hh := p.off _ hx
  rw [residual4,h₀,sub_zero,shifted_row,h₀,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (scale_ne q (tone_ne d)))).resolve_left
    (sign_ne ha)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
