module

public import ConductorDescent.Applications.CensusHalf

/-!
# Reading fifth roots inside a larger alphabet

Assign digit zero to every entry outside the fifth roots. A power
coprime to the larger order cannot carry such an entry into the
fifth roots. Thus reading the digits commutes with every allowed
alphabet change, even on pairs of higher conductor.
-/

public section

namespace ConductorDescent.Census

/-- Read a power of the chosen fifth root, assigning zero outside its alphabet. -/
noncomputable def readLetter (ζ z : ℂ) : ZMod 5 := by
  classical
  exact if h : ∃ d : ZMod 5, ζ ^ d.val = z then h.choose else 0

/-- Read both rows in additive coordinates. -/
@[expose]
noncomputable def readPair (ζ : ℂ) (P : CyclicPair 24) : Words :=
  (fun x => readLetter ζ (P.1 (Multiplicative.ofAdd x)),
    fun x => readLetter ζ (P.2 (Multiplicative.ofAdd x)))

variable {ζ z : ℂ} {a m : ℕ}

theorem read_power (hζ : IsPrimitiveRoot ζ 5) (d : ZMod 5) :
    readLetter ζ (ζ ^ d.val) = d := by
  have he : ∃ e : ZMod 5, ζ ^ e.val = ζ ^ d.val := ⟨d, rfl⟩
  rw [readLetter, dite_eq_left he]
  exact ZMod.val_injective _ (hζ.pow_inj he.choose.val_lt d.val_lt he.choose_spec)

theorem read_evaluate (hζ : IsPrimitiveRoot ζ 5) (P : Words) :
    readPair ζ (evaluate ζ P) = P := by
  exact Prod.ext (funext fun x => read_power hζ (P.1 x))
    (funext fun x => read_power hζ (P.2 x))

private theorem outside (hζ : IsPrimitiveRoot ζ 5) (h : z ^ 5 ≠ 1) : readLetter ζ z = 0 := by
  have he : ¬ ∃ e : ZMod 5, ζ ^ e.val = z := by
    rintro ⟨e, rfl⟩
    apply h
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [readLetter, dite_eq_right he]

private theorem inside (hζ : IsPrimitiveRoot ζ 5) (h : z ^ 5 = 1) :
    ∃ e : ZMod 5, ζ ^ e.val = z := by
  obtain ⟨d, hd, he⟩ := hζ.eq_pow_of_pow_eq_one h
  exact ⟨(d : ZMod 5), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd, he]⟩

theorem scaled_letter (hζ : IsPrimitiveRoot ζ 5) (m : ℕ) (d : ZMod 5) :
    ζ ^ ((m : ZMod 5) * d).val = (ζ ^ d.val) ^ m := by
  rw [← pow_mul, Nat.mul_comm]
  conv => rhs; rw [pow_eq_pow_mod _ hζ.pow_eq_one, ← ZMod.val_natCast,
    Nat.cast_mul, ZMod.natCast_zmod_val]

theorem read_scaled (hζ : IsPrimitiveRoot ζ 5) (hz : z ^ (5 ^ a) = 1)
    (hm : m.Coprime (5 ^ a)) : readLetter ζ (z ^ m) = (m : ZMod 5) * readLetter ζ z := by
  by_cases h : z ^ 5 = 1
  · obtain ⟨e, rfl⟩ := inside hζ h
    rw [← scaled_letter hζ, read_power hζ, read_power hζ]
  have hn : (z ^ m) ^ 5 ≠ 1 := by
    intro he
    apply h
    apply (pow_eq_one_iff_of_coprime hm).mp
    rw [← pow_mul, Nat.mul_comm, pow_mul, he, ← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
    exact ⟨rfl, rfl⟩
  rw [outside hζ hn, outside hζ h, mul_zero]

theorem read_star (hζ : IsPrimitiveRoot ζ 5) (z : ℂ) :
    readLetter ζ (star z) = -readLetter ζ z := by
  by_cases h : z ^ 5 = 1
  · obtain ⟨e, rfl⟩ := inside hζ h
    rw [← neg_letter hζ, read_power hζ, read_power hζ]
  have hn : star z ^ 5 ≠ 1 := by
    intro he
    apply h
    rw [← star_pow] at he
    simpa only [star_star, star_one] using congrArg star he
  rw [outside hζ hn, outside hζ h, neg_zero]

end ConductorDescent.Census
