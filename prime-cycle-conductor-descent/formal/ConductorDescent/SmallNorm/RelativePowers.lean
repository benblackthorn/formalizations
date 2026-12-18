module

public import ConductorDescent.SmallNorm.PrimeSlices
import ConductorDescent.SmallNorm.RelativeValues
import ConductorDescent.SmallNorm.IntegralSums
import ConductorDescent.SmallNorm.TwoTerms

/-!
# The powers fixing the lower alphabet

For a repeated prime `r`, every exponent `1 + m t` is a unit modulo `r m`.
Thus the sum of the weighted slices has squared modulus two at every frequency.
For a prime occurring once we prescribe the frequency modulo `r` by the
Chinese remainder theorem, keeping the residue one modulo `m`.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {r m : ℕ} {z : ℂ}

/-- Removing the phase of a single nonzero slice preserves the squared modulus. -/
theorem drop_phase {k : ℕ} (hk : 0 < k) {a b : ℂ} (ha : a ∈ roots k)
    (h : z = a * b) (two : z * star z = 2) : b * star b = 2 := by
  rw [h, star_mul', mul_mul_mul_comm, star_eq_inv hk.ne' ha,
    mul_inv_cancel₀ (letter_ne_zero hk.ne' ha), one_mul] at two
  exact two

/-- Removing one copy of a repeated odd prime leaves one nonzero slice. -/
theorem repeated_drop (ho : Odd r) (hm : 0 < m) (hd : r ∣ m)
    (hz : z ∈ AddSubgroup.closure (roots (r * m))) (two : z * star z = 2) :
    ∃ a ∈ roots (r * m), ∃ b ∈ AddSubgroup.closure (roots m), z = a * b ∧ b * star b = 2 := by
  have hk := Nat.mul_pos ho.pos hm
  let η := root (r * m)
  have hη : IsPrimitiveRoot η (r * m) := root_primitive _ hk.ne'
  have hβ : IsPrimitiveRoot (η ^ m) r := hη.pow hk (mul_comm _ _)
  obtain ⟨c, hc, eq⟩ := expand_slices ho.pos hm hβ hz
  let d := fun i : Fin r => c i * η ^ i.val
  obtain ⟨powers, total⟩ := repeated_values ho.pos hm hd hc hη.pow_eq_one hβ
    (by rw [eq]; exact two)
  have whole : (∑ i, c i * star (c i)) = ((2 : ℕ) : ℂ) := by
    simpa only [Nat.cast_ofNat] using total
  have size : (univ.filter fun i => d i ≠ 0).card ≤ 2 := by
    apply (card_le_card ?_).trans (support_bound hm c hc whole)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, left_ne_zero_of_mul ((mem_filter.mp hi).2)⟩
  obtain ⟨i, one⟩ := single_slice ho hβ size (fun t _ _ => powers t)
  have form : z = η ^ i.val * c i := by
    have w : wave d 1 = wave c η := by simp [d, wave]
    simpa [w, eq, d, mul_comm] using one 1
  have letter : η ^ i.val ∈ roots (r * m) := letter_pow hη.pow_eq_one
  exact ⟨_, letter, _, hc i, form, drop_phase hk letter form two⟩

/-- A prime occurring just once gives the squared modulus identity at every
nonzero frequency. -/
theorem simple_powers (hr : r.Prime) (hm : 0 < m) (cop : r.Coprime m)
    (hz : z ∈ AddSubgroup.closure (roots (r * m))) (two : z * star z = 2) :
    ∃ c : Fin r → ℂ, (∀ i, c i ∈ AddSubgroup.closure (roots m)) ∧ wave c (root r) = z ∧
      ∀ t : ℕ, 0 < t → t < r →
        wave c (root r ^ t) * star (wave c (root r ^ t)) = 2 := by
  have hβ := root_primitive r hr.ne_zero
  obtain ⟨c, hc, eq⟩ := expand_slices hr.pos hm (hβ.pow_of_coprime _ cop.symm) hz
  refine ⟨c, hc, eq, ?_⟩
  exact simple_values hr hm cop hc hβ.pow_eq_one (by rw [eq]; exact two)

end ConductorDescent.SmallNorm
