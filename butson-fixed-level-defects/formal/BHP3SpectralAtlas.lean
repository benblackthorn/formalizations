module

public import BHP3GaussDual
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.EquivFin

public section

/- Primary letters are indexed by k; d^k changes the character, then
the ordinary motions x,y run through the copies of that same factor.
No rank or spectral comparison appears in this inverse. -/
namespace BHP3Rect.Spectrum
open Transport

/-- Four generic choices and two special choices at each power of two. -/
abbrev Shell := Bits ⊕ Bool
/-- Frequency labels consisting of the origin and four sets of six nonzero modes. -/
abbrev Tag := Unit ⊕ (Fin 4 × Shell)

/-- Iterate the dual multiplier on the plane of Fourier frequencies. -/
@[expose] def turn : ℕ → Plane → Plane
  | 0, ν => ν
  | k+1, ν => dualD (turn k ν)

/-- Optionally negate the given frequency. -/
@[expose] def reflectIf (b : Bool) (ν : Plane) : Plane := if b then dualX ν else ν
/-- Optionally apply the dual transformation for exchanging the two axes. -/
@[expose] def crossIf (b : Bool) (ν : Plane) : Plane := if b then dualY ν else ν

/-- Frequency from the generic representative by multiplier, exchange and reflection. -/
@[expose] def genAt (k : Fin 4) (i : Bits) : Plane :=
  reflectIf i.1 (crossIf i.2 (turn k.val (1,0)))

/-- Frequency from the special representative by multiplier and reflection. -/
@[expose] def speAt (k : Fin 4) (i : Bool) : Plane :=
  reflectIf i (turn k.val (3,1))

/-- Plane frequency corresponding to the chosen label. -/
@[expose] def address : Tag → Plane
  | .inl _ => 0
  | .inr (k,.inl i) => genAt k i
  | .inr (k,.inr i) => speAt k i

-- D² = 3I. The scale is ±1 or ±3 after removing the direction.
/-- Index the frequency orbit by the parity choice and the magnitude class up to sign. -/
private def wheel (odd : Bool) (a : F) : Fin 4 :=
  if a = 3 ∨ a = -3 then (if odd then 3 else 2) else (if odd then 1 else 0)

/-- Record the negative sign in the two pairs of nonzero residues modulo five. -/
private def negBit (a : F) : Bool := decide (a = -1 ∨ a = -3)

/-- Decode a plane frequency into the origin or its orbit label. -/
private def unslot (ν : Plane) : Tag :=
  let x := ν.1
  let y := ν.2
  if ν = 0 then .inl ()
  else if y = 0 then .inr (wheel false x,.inl (negBit x,false))
  else if x = 0 then .inr (wheel true (2*y),.inl (negBit (2*y),true))
  else if y = 3*x then .inr (wheel false y,.inl (negBit y,true))
  else if y = -x then .inr (wheel true x,.inl (negBit x,false))
  else if y = x then .inr (wheel true x,.inr (negBit x))
  else .inr (wheel false y,.inr (negBit y))

private theorem undo_address : Function.LeftInverse unslot address := by
  rintro (a | ⟨k, i | i⟩)
  · cases a
    decide
  · rcases i with ⟨p,q⟩
    fin_cases k <;> cases p <;> cases q <;> decide
  · fin_cases k <;> cases i <;> decide

/-- Bijection between the structured labels and all 25 plane frequencies. -/
noncomputable def atlas : Tag ≃ Plane :=
  Equiv.ofBijective address ((Fintype.bijective_iff_injective_and_card address).mpr
    ⟨undo_address.injective, by decide⟩)

theorem address_atlas_symm (ν : Plane) : address (atlas.symm ν) = ν :=
  atlas.apply_symm_apply ν

theorem address_injective : Function.Injective address := undo_address.injective

theorem multiplicity {R : Type*} [CommMonoid R] (f : Plane → R) (g s : Fin 4 → R)
    (hg : ∀ k i, f (genAt k i) = g k) (hs : ∀ k i, f (speAt k i) = s k) :
    (∏ ν, f ν) = f 0 * ∏ k, (g k)^4 * (s k)^2 := by
  rw [← Equiv.prod_comp atlas f]
  change (∏ a : Tag, f (address a)) = _
  rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
  change f 0 * (∏ k : Fin 4, ∏ i : Shell, f (address (.inr (k,i)))) = _
  apply congrArg (f 0 * ·)
  apply Finset.prod_congr rfl
  intro k _
  rw [Fintype.prod_sum_type]
  change (∏ i : Bits, f (genAt k i)) * (∏ i : Bool, f (speAt k i)) = _
  simp only [hg, hs, Finset.prod_const, Finset.card_univ,
    show Fintype.card Bits = 4 by decide, show Fintype.card Bool = 2 by decide]

end BHP3Rect.Spectrum
