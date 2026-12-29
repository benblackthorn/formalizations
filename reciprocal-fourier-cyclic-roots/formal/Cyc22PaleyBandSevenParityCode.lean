module

public import Cyc22PaleyBandSevenParityDecode
public import Cyc22PaleySixFieldLabels
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

/-- Center with a choice of symmetric or skew frame parameters. -/
abbrev Code := F × ((Bool × Fin 5) ⊕ (Bool × Fin 10))

/-- Boolean choice between straight and gap frames. -/
@[expose] def symKind (b : Bool) : Kind := if b then .straight else .gap

/-- Boolean choice between fifth and sixth frames. -/
@[expose] def skewKind (b : Bool) : Kind := if b then .fifth else .sixth

theorem sym_inj : Function.Injective symKind := by
  intro x y
  cases x <;> cases y <;> decide

theorem skew_inj : Function.Injective skewKind := by
  intro x y
  cases x <;> cases y <;> decide

theorem sym_skew (x y : Bool) : symKind x ≠ skewKind y := by
  cases x <;> cases y <;> decide

theorem skew_alt (x : Bool) : skewKind x = .fifth ∨ skewKind x = .sixth := by
  cases x <;> decide

/-- Residue set drawn from the center, frame kind and scale. -/
@[expose] def code : Code → Keys
  | (k,.inl (b,i)) => (draw (symKind b) k (fourRay i) (four_ray_ne i)).points
  | (k,.inr (b,i)) => (draw (skewKind b) k (SixField.step i) (SixField.step_ne i)).points

theorem code_size (x : Code) : (code x).card = 4 := by
  rcases x with ⟨k,⟨b,i⟩|⟨b,i⟩⟩ <;> rw [code,Panel.card]

theorem code_inj : Function.Injective code := by
  rintro ⟨k,⟨b,i⟩|⟨b,i⟩⟩ ⟨l,⟨c,j⟩|⟨c,j⟩⟩ h <;> rw [code,code] at h
  · obtain ⟨hk,hb,hi,_⟩ := draw_eq h
    have hb' := sym_inj hb
    have hi' := four_ray_inj i j (hi.resolve_right (four_ray_avoid i j))
    rw [hk,hb',hi']
  · exact (sym_skew b c (draw_eq h).2.1).elim
  · exact (sym_skew c b (draw_eq h).2.1.symm).elim
  · obtain ⟨hk,hb,_,hi⟩ := draw_eq h
    have hb' := skew_inj hb
    have hi' := SixField.step_inj i j (hi (skew_alt b))
    rw [hk,hb',hi']

theorem code_card : Fintype.card Code = 330 := by
  simp [Code,Fintype.card_prod,Fintype.card_sum,ZMod.card]

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
