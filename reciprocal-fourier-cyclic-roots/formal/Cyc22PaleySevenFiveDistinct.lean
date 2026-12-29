module

public import Cyc22PaleySevenFiveNames

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

theorem kind (b : Bool) (y : F) (i : Fin 5) :
    (keys (rowAt (b,y,i)) 0).card = if b then 5 else 2 := by
  cases b
  · change (keys (pack (narrow y i) (wider y i)) 0).card = 2
    rw [pack_even,thin_size]
  change (keys (pack (wider y i) (narrow y i)) 0).card = 5
  rw [pack_even,wide_size]

theorem small_side (b : Bool) (y : F) (i : Fin 5) :
    keys (rowAt (b,y,i)) (if b then 1 else 0) = fourWings y i := by
  cases b
  · change keys (pack (narrow y i) (wider y i)) 0 = narrow y i
    rw [pack_even]
  change keys (pack (wider y i) (narrow y i)) 1 = narrow y i
  rw [pack_odd]

theorem row_inj : Function.Injective rowAt := by
  rintro ⟨b,y,i⟩ ⟨c,z,j⟩ e
  have d := congrArg (fun u => (keys u 0).card) e
  change (keys (rowAt (b,y,i)) 0).card = (keys (rowAt (c,z,j)) 0).card at d
  rw [kind,kind] at d
  have hc : b = c := by revert d; cases b <;> cases c <;> decide
  subst c
  have f : fourWings y i = fourWings z j := by
    rw [← small_side b y i,e,small_side]
  obtain ⟨rfl,rfl⟩ := four_wings_unique f
  rfl

theorem col_inj : Function.Injective colAt := by
  rintro ⟨b,y,i⟩ ⟨c,z,j⟩ e
  have d := congrArg doubles e
  rw [(col_at _).2.2,(col_at _).2.2] at d
  change (if b then 1 else 0 : ℕ) = (if c then 1 else 0) at d
  have hc : b = c := by revert d; cases b <;> cases c <;> decide
  subst c
  have hp : red b y (SixField.step i) = red b z (SixField.step j) := by
    have t := congrArg (fun u => keys u 0) e
    simpa only [colAt,pack_even] using t
  obtain ⟨rfl,hs⟩ := recover_scale (SixField.step_ne i) (SixField.step_ne j) hp
  rw [SixField.step_inj _ _ hs]

theorem pair_inj : Function.Injective readPair := by
  intro u v e
  exact Prod.ext (row_inj (congrArg Prod.fst e)) (col_inj (congrArg Prod.snd e))

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
