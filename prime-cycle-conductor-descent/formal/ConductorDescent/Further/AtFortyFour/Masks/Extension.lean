module

public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The odd-degree field for the eleven frequencies

An eleventh root lives in the field of 243 elements. The same
field has no square root of minus one. The latter fact lets us
keep all four fibres over one field even in the cyclic case.
-/

public section

namespace ConductorDescent.FortyFour

/-- The field of 243 elements, containing the eleventh roots of unity. -/
abbrev E := GaloisField 3 5

/-- Include the ternary prime field in the field used for the eleven-cycle transforms. -/
@[expose]
noncomputable def embed : ZMod 3 →+* E := algebraMap (ZMod 3) E

theorem minus_ne : (-1 : E) ≠ 1 := by
  have : Fact (2 < 3) := ⟨by decide⟩
  exact CharP.neg_one_ne_one E 3

theorem anisotropic {x y : E} (h : x^2 + y^2 = 0) : x = 0 ∧ y = 0 := by
  have : Fintype E := Fintype.ofFinite E
  have card : Fintype.card E = 243 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by decide)]
    rfl
  by_cases hy : y = 0
  · exact ⟨sq_eq_zero_iff.mp (by simpa [hy] using h), hy⟩
  have hx : x ≠ 0 := fun hh => hy (sq_eq_zero_iff.mp (by simpa [hh] using h))
  have hs : (x/y)^2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hy), neg_one_mul]
    exact eq_neg_of_add_eq_zero_left h
  have hu := FiniteField.pow_card_sub_one_eq_one (x/y) (div_ne_zero hx hy)
  rw [card, show 243-1 = 2*121 from rfl, pow_mul, hs,
    Odd.neg_one_pow (by decide : Odd 121)] at hu
  exact (minus_ne hu).elim

/-- A nonprincipal frequency of the eleven-cycle. -/
structure Frequency where
  /-- Values of the chosen nonprincipal character on positions modulo eleven. -/
  wave : ZMod 11 → E
  zero : wave 0 = 1
  add : ∀ x y, wave (x + y) = wave x * wave y
  proper : wave 1 ≠ 1

namespace Frequency

theorem exists_wave : Nonempty Frequency := by
  have : Fintype Eˣ := Fintype.ofFinite _
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Eˣ) 11 (by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card _ _ (by decide)]
    decide)
  have ord : orderOf (u : E) = 11 := orderOf_units.trans hu
  refine ⟨⟨fun x => (u : E)^x.val, ?_, ?_, ?_⟩⟩
  · rw [ZMod.val_zero, pow_zero]
  · intro x y
    rw [ZMod.val_add, ← pow_add]
    simpa only [ord] using pow_mod_orderOf (u : E) (x.val+y.val)
  rw [ZMod.val_one, pow_one]
  intro h
  rw [h, orderOf_one] at ord
  contradiction

/-- The reciprocal character obtained by negating each position. -/
@[expose]
noncomputable def reflect (w : Frequency) : Frequency where
  wave x := w.wave (-x)
  zero := by rw [neg_zero, w.zero]
  add x y := by rw [neg_add, w.add]
  proper := by
    intro h
    have h' := w.add 1 (-1)
    rw [add_neg_cancel, w.zero, h, mul_one] at h'
    exact w.proper h'.symm

theorem sum_zero (w : Frequency) : ∑ j, w.wave j = 0 := by
  apply (mul_left_cancel₀ (sub_ne_zero.mpr w.proper))
  rw [mul_zero, sub_mul, one_mul, Finset.mul_sum, sub_eq_zero]
  simp_rw [← w.add]
  exact Equiv.sum_comp (Equiv.addLeft 1) w.wave

end Frequency

end ConductorDescent.FortyFour
