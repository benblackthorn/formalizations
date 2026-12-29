module

public import RFT31Mod60Phase
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

theorem chooseAlphabet {u : ℂ} (hu : IsPrimitiveRoot u 3) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ 60 ∧ ζ ^ 20 = u := by
  obtain ⟨w,hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w 60 :=
    ⟨_,Complex.isPrimitiveRoot_exp 60 (by decide)⟩
  obtain ⟨i,hi,he⟩ := (third hw).eq_pow_of_pow_eq_one hu.pow_eq_one
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases_i with rfl | rfl | rfl
  · rw [pow_zero] at he
    exact ((hu.pow_ne_one_of_pos_of_lt (l := 1) (by decide) (by decide))
      (by rw [pow_one, he])).elim
  · rw [pow_one] at he
    exact ⟨w,hw,he⟩
  · refine ⟨w ^ 41, hw.pow_of_coprime 41 (by decide), ?_⟩
    calc
      (w ^ 41) ^ 20 = (w ^ 20) ^ 41 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ = (w ^ 20) ^ (3 * 13 + 2) := rfl
      _ = u := by rw [pow_add, pow_mul, (third hw).pow_eq_one, one_pow, one_mul, he]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
