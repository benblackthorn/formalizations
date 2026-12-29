module

public import RFT31Mod60Statement
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {ζ : ℂ}

theorem fifth (hζ : IsPrimitiveRoot ζ 60) : IsPrimitiveRoot (ζ ^ 12) 5 :=
  hζ.pow_of_dvd (by decide : (12 : ℕ) ≠ 0) (by decide)

theorem twelfth (hζ : IsPrimitiveRoot ζ 60) : IsPrimitiveRoot (ζ ^ 5) 12 :=
  hζ.pow_of_dvd (by decide : (5 : ℕ) ≠ 0) (by decide)

theorem sixth (hζ : IsPrimitiveRoot ζ 60) : IsPrimitiveRoot (ζ ^ 10) 6 :=
  hζ.pow_of_dvd (by decide : (10 : ℕ) ≠ 0) (by decide)

theorem third (hζ : IsPrimitiveRoot ζ 60) : IsPrimitiveRoot (ζ ^ 20) 3 :=
  hζ.pow_of_dvd (by decide : (20 : ℕ) ≠ 0) (by decide)

theorem phasePow (hζ : IsPrimitiveRoot ζ 60) (k : Fin 12) : ((ζ ^ 5) ^ k.val) ^ 12 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, (twelfth hζ).pow_eq_one, one_pow]

/-- Parameter turn obtained by taking the fifth power of the chosen root as phase unit. -/
noncomputable def phaseTurn (hζ : IsPrimitiveRoot ζ 60) (m : Move60) : Turn :=
  ⟨(ζ ^ 5) ^ m.phase.val,phasePow hζ m.phase,m.reflect⟩

theorem turnRead (hζ : IsPrimitiveRoot ζ 60) (m : Move60) :
    turn (phaseTurn hζ m) (ζ ^ 12) = ζ ^ shift m := by
  have hn := hζ.ne_zero (by decide)
  change (ζ ^ 5) ^ m.phase.val * (if m.reflect then (ζ ^ 12)⁻¹ else ζ ^ 12) =
    ζ ^ (((5 : ℕ) : ℤ) * (m.phase.val : ℤ) +
      (if m.reflect then -((12 : ℕ) : ℤ) else ((12 : ℕ) : ℤ)))
  rw [zpow_add₀ hn, zpow_mul]
  cases hr : m.reflect <;> simp only [Bool.false_eq_true, ite_true, ite_false, zpow_neg,
    zpow_natCast]

theorem allTurns (hζ : IsPrimitiveRoot ζ 60) (p : Turn) (g : Frame) :
    ∃ m : Move60, phaseTurn hζ m = p ∧ m.frame = g := by
  obtain ⟨a,ha,b⟩ := p
  obtain ⟨i,hi,he⟩ := (twelfth hζ).eq_pow_of_pow_eq_one ha
  subst a
  exact ⟨⟨⟨i,hi⟩,b,g⟩,rfl,rfl⟩

theorem exactMod (hζ : IsPrimitiveRoot ζ 60) (x y : ℤ) :
    (60 : ℤ) ∣ x - y ↔ ζ ^ x = ζ ^ y := by
  have hn := hζ.ne_zero (by decide)
  change ((60 : ℕ) : ℤ) ∣ x - y ↔ _
  rw [← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ hn, div_eq_one_iff_eq (zpow_ne_zero _ hn)]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
