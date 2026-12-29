module

public import Cyc22TwelveCharacter
public import Cyc22TwelveAgree
public import Cyc22TwelveFoldDigits

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

namespace Palette

/-- First four colours are ordinary sign pairs (++,+-,-+,--), followed by
    the exceptional pairs (0,-) and (+,0). All labels are retained separately. -/
@[expose] def left (i : Fin 6) : ℤ :=
  if i = 4 then 0 else if i = 2 ∨ i = 3 then -1 else 1

/-- Second coordinate of a point in the finite palette. -/
@[expose] def right (i : Fin 6) : ℤ :=
  if i = 5 then 0 else if i = 0 ∨ i = 2 then 1 else -1

/-- Weight assigned to a palette point. -/
@[expose] def weight (i : Fin 6) : ℕ :=
  if i = 4 ∨ i = 5 then 1 else if i = 2 then 3 else 2

theorem palette_exists (x : K) :
    ∃ i : Fin 6, chi x = (left i : ℂ) ∧ chi (x-1) = (right i : ℂ) := by
  by_cases h0 : x = 0
  · subst x
    exact ⟨4,by norm_num [chi_zero,chi_one,chi_minus,left,right]⟩
  by_cases h1 : x = 1
  · subst x
    exact ⟨5,by norm_num [chi_zero,chi_one,left,right]⟩
  rcases chi_sign h0 with h | h <;>
    rcases chi_sign (sub_ne_zero.mpr h1) with g | g
  · exact ⟨0,by norm_num [h,g,left,right]⟩
  · exact ⟨1,by norm_num [h,g,left,right]⟩
  · exact ⟨2,by norm_num [h,g,left,right]⟩
  · exact ⟨3,by norm_num [h,g,left,right]⟩

/-- Chosen palette index for a residue. -/
@[expose] def shade (x : K) : Fin 6 := Classical.choose (palette_exists x)

theorem left_read (x : K) : chi x = (left (shade x) : ℂ) :=
  (Classical.choose_spec (palette_exists x)).1

theorem right_read (x : K) : chi (x-1) = (right (shade x) : ℂ) :=
  (Classical.choose_spec (palette_exists x)).2

theorem chi_eq {x y : K} : chi x = chi y ↔ x^5 = y^5 := by
  constructor
  · intro h
    apply Fold.digit_power
    apply (algebraMap ℚ ℂ).injective
    rw [Fold.digit_complex,Fold.digit_complex,h]
  · exact fun h => congrArg up h

theorem chi_at_zero {x : K} : chi x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rcases chi_sign hx with hp | hp <;> rw [hp] at h <;> norm_num at h
  · rintro rfl
    exact chi_zero

theorem fourth (x : K) : shade x = 4 ↔ x = 0 := by
  have h : ∀ i : Fin 6, left i = 0 ↔ i = 4 := by decide
  rw [← h,← chi_at_zero,left_read]
  norm_cast

theorem fifth (x : K) : shade x = 5 ↔ x = 1 := by
  have h : ∀ i : Fin 6, right i = 0 ↔ i = 5 := by decide
  rw [← h,show x = 1 ↔ x-1 = 0 from sub_eq_zero.symm,← chi_at_zero,right_read]
  norm_cast

theorem diagonal (x : K) : x ∈ agree ↔ shade x = 0 ∨ shade x = 3 := by
  have h : ∀ i : Fin 6, left i = right i ↔ i = 0 ∨ i = 3 := by decide
  rw [agree_mem,← chi_eq,left_read,right_read,← h]
  norm_cast

end Palette

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
