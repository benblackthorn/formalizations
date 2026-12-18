module

public import ConductorDescent.Census24.PositiveArithmetic

/-!
# Reading a periodic array

Give one array a final zero and then repeat at relatively prime
periods. The two original indices are the residues of the new
index modulo those periods.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

variable {p k t : ℕ} {f : ℕ → ℕ}

theorem repeat_pack (hp : 0 < p) (ht : t ≤ 2^k) (hf : ∀ j < p, f j < 2^17) :
    tile (17*p) (pack 17 f p) k t = pack 17 (fun i => f (i%p)) (t*p) := by
  rw [Nat.mul_comm 17 p, tile_eq _ _ ht]
  have hw : 0 < 17 := by decide
  have hw' := Nat.mul_pos hp hw
  have h₀ (i : ℕ) (_ : i < t) : pack 17 f p < 2^(p*17) := pack_lt hw hf
  have h₁ (i : ℕ) (_ : i < t*p) : f (i%p) < 2^17 := hf _ (Nat.mod_lt _ hp)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < t*(p*17)
  · rw [test_pack hw' h₀ hi, test_pack hw hf (Nat.mod_lt _ hw'),
      test_pack hw h₁ (by rwa [Nat.mul_assoc]), Nat.mod_mul_left_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((pack_lt hw' h₀).trans_le hl)]
  rw [← Nat.mul_assoc] at hl
  rw [Nat.testBit_lt_two_pow ((pack_lt hw h₁).trans_le hl)]

/-- Give the second array one extra position. -/
@[expose]
def pad (f : ℕ → ℕ) (i : ℕ) := if i < 462 then f i else 0

theorem pad_pack (f : ℕ → ℕ) : pack 17 f 462 = pack 17 (pad f) 463 := by
  conv_rhs =>
    rw [show 463 = 462+1 by rfl, pack, show pad f 462 = 0 by simp [pad],
      mul_zero, add_zero]
  exact pack_congr fun i hi => (ite_eq_left hi).symm

end ConductorDescent.Pentagon.Positive
