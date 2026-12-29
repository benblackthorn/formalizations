module

public import Cyc22EraseFourOneSlot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

variable {q : ℂ}

theorem wave_pow (hq : IsPrimitiveRoot q 22) (w : MapKey) (n : ℕ) :
    Sound.wave q w 1 ^ n = Sound.wave q w (n : F) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, wave_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, wave_add hq]

theorem wave_order (hq : IsPrimitiveRoot q 22) (w : MapKey) :
    IsPrimitiveRoot (Sound.wave q w 1) 11 := by
  have period : Sound.wave q w 1 ^ 11 = 1 := by
    rw [wave_pow hq, show ((11 : ℕ) : F) = 0 by decide, wave_zero]
  refine ⟨period, ?_⟩
  intro n e
  let r : Fin 11 := ⟨n % 11, Nat.mod_lt _ (by decide)⟩
  have er : Sound.wave q w 1 ^ r.val = 1 := by
    calc
      _ = Sound.wave q w 1 ^ (n % 11 + 11 * (n / 11)) := by
        rw [pow_add, pow_mul, period, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div, e]
  have cast : ∀ i : Fin 11, (i.val : F) = fld i := by decide
  rw [wave_pow hq, cast] at er
  have zero : fld r = 0 := by
    by_contra nonzero
    exact wave_ne hq w nonzero er
  apply Nat.dvd_of_mod_eq_zero
  exact congrArg Fin.val (show r = 0 from zero)

theorem powers (hq : IsPrimitiveRoot q 22) (w : MapKey) :
    LinearIndependent ℚ (fun i : Fin 10 => Sound.wave q w 1 ^ i.val) := by
  have deg : (minpoly ℚ (Sound.wave q w 1)).natDegree = 10 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat (wave_order hq w) (by decide),
      Polynomial.natDegree_cyclotomic, Nat.totient_prime (by decide : Nat.Prime 11)]
  have li := linearIndependent_pow (K := ℚ) (Sound.wave q w 1)
  rw [deg] at li
  exact li

/-- A missing label, not a new root, puts the four powers into the basis. -/
theorem sparse (hq : IsPrimitiveRoot q 22) (w : MapKey) (H : Finset Key)
    (size : H.card = 4) :
    ∃ scale : ℂ, LinearIndependent ℚ (fun h : ↥H => scale * Sound.wave q w (-fld h.val)) := by
  have hole : ∃ b : Key, b ∉ H := by
    by_contra full
    have e : H = Finset.univ := by
      ext b
      exact iff_of_true (by by_contra bad; exact full ⟨b,bad⟩) (Finset.mem_univ _)
    rw [e] at size
    exact (by decide : (Finset.univ : Finset Key).card ≠ 4) size
  obtain ⟨b, out⟩ := hole
  have shift : ∀ i j : Key, i ≠ j → ∃ t : Fin 10, (t.val : F) = fld i - 1 + -fld j := by
    decide
  have code (h : ↥H) := shift b h.val (by
    intro e
    exact out (e.symm ▸ h.property))
  let index : ↥H → Fin 10 := fun h => Classical.choose (code h)
  have read (h : ↥H) : ((index h).val : F) = fld b - 1 + -fld h.val :=
    Classical.choose_spec (code h)
  have inj : Function.Injective index := by
    intro x y same
    have e := (read x).symm.trans ((congrArg (fun i : Fin 10 => (i.val : F)) same).trans (read y))
    have t : -fld x.val = -fld y.val := add_left_cancel e
    have u : fld x.val = fld y.val := by simpa only [neg_neg] using congrArg Neg.neg t
    exact Subtype.ext u
  refine ⟨Sound.wave q w (fld b - 1), ?_⟩
  have eq : (fun h : ↥H => Sound.wave q w (fld b - 1) * Sound.wave q w (-fld h.val)) =
      (fun i : Fin 10 => Sound.wave q w 1 ^ i.val) ∘ index := by
    funext h
    change _ = Sound.wave q w 1 ^ (index h).val
    rw [wave_pow hq, read, wave_add hq]
  rw [eq]
  exact (powers hq w).comp index inj

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
