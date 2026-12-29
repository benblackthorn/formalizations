module

public import BHT11DirectCharacters
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace BHT11Direct.SpikeCheck
open BHT11Direct.Sectors
open scoped ComplexConjugate

variable {q p : ℕ} [NeZero q] [NeZero p] {ζ η : ℂ}

theorem law (hz : IsPrimitiveRoot ζ q) : RootLaw q ζ where
  at_zero := by simp [phase]
  plus := by
    intro x y
    unfold phase
    rw [ZMod.val_add, ← pow_add]
    let k := x.val + y.val
    calc
      _ = ζ ^ (k % q) * ζ ^ (q * (k / q)) := by
        rw [pow_mul, hz.pow_eq_one, one_pow, mul_one]
      _ = _ := by rw [← pow_add, Nat.mod_add_div]
  unit := by
    rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (NeZero.ne q)]
    simp

theorem separate (hz : IsPrimitiveRoot ζ q) :
    Function.Injective (fun x : ZMod q => phase ζ x) := by
  intro x y e
  change phase ζ x = phase ζ y at e
  have one : phase ζ (x-y) = 1 := by
    rw [(law hz).minus, e, ← (law hz).minus, sub_self, (law hz).at_zero]
  change ζ ^ (x-y).val = 1 at one
  have d := (hz.pow_eq_one_iff_dvd (x-y).val).mp one
  have small := ZMod.val_lt (x-y)
  have zero : (x-y).val = 0 := by
    by_contra h
    exact (not_le_of_gt small) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) d)
  have e0 := ZMod.natCast_zmod_val (x-y)
  rw [zero, Nat.cast_zero] at e0
  exact sub_eq_zero.mp e0.symm

theorem characters (hz : IsPrimitiveRoot ζ q) (he : IsPrimitiveRoot η p) :
    Characters q p ζ η where
  base := law hz
  clock := law he
  base_inj := separate hz
  clock_inj := separate he

end BHT11Direct.SpikeCheck
