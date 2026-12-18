module

public import ConductorDescent.SmallNorm.EightWeight
public import ConductorDescent.SmallNorm.HalfTest

/-!
# Reading an eight-site code

Use one row phase and at most one external phase. Products inside
a coset have the indicated exponent difference. Products between
the two cosets receive weight zero.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

open Boundary Finset

universe u

variable {ξ z a : ℂ} {X : Multiset ℂ} {W : Code}

/-- A representative of a coset different from the base. -/
@[expose]
def External (z : ℂ) : Prop := z * star z = 1 ∧ z ^ 105 ≠ 1

/-- Decode one letter including its external phase. -/
@[expose]
noncomputable def read (ξ z : ℂ) (i : ℕ) : ℂ :=
  (if i / 105 = 0 then 1 else z) * ξ ^ (i % 105)

/-- A realization on occurrences, allowing an overall phase. -/
@[expose]
def Fits (ξ : ℂ) (W : Code) (X : Multiset ℂ) : Prop :=
  ∃ a z : ℂ, a * star a = 1 ∧ External z ∧ X = rowBag (fun i => a * read ξ z (W i))

theorem Fits.labels (h : IsPrimitiveRoot ξ 105) (fits : Fits ξ W X) :
    (powerImage 105 X).card ≤ 2 := by
  obtain ⟨a, z, _, _, rfl⟩ := fits
  have sub : powerImage 105 (rowBag (fun i => a * read ξ z (W i))) ⊆
      {a ^ 105, (a * z) ^ 105} := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hb)
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv
    simp only [mem_insert, mem_singleton, read, mul_pow, pow_right_comm ξ _ 105,
      h.pow_eq_one, one_pow, mul_one]
    split <;> simp
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

private theorem difference (h : IsPrimitiveRoot ξ 105) (i j : ℕ) :
    ξ ^ (i % 105) * star (ξ ^ (j % 105)) = ξ ^ (i % 105 + 105 - j % 105) := by
  have hj : ξ ^ (j % 105) ∈ roots 105 := letter_pow h.pow_eq_one
  rw [star_eq_inv (by decide : 105 ≠ 0) hj, ← div_eq_mul_inv]
  apply (div_eq_iff (letter_ne_zero (by decide : 105 ≠ 0) hj)).mpr
  rw [← pow_add, Nat.sub_add_cancel (by omega), pow_add, h.pow_eq_one, mul_one]

private theorem edge_value (h : IsPrimitiveRoot ξ 105) (ext : External z)
    (ha : a * star a = 1) {i j : ℕ} (hi : i < 210) (hj : j < 210) :
    evaluate ξ (a * read ξ z i * star (a * read ξ z j)) = edge i j := by
  rw [star_mul', mul_mul_mul_comm, ha, one_mul, read, read, star_mul',
    mul_mul_mul_comm, difference h]
  have power : (ξ ^ (i % 105 + 105 - j % 105)) ^ 105 = 1 := letter_pow h.pow_eq_one
  rw [edge]
  by_cases eq : i / 105 = j / 105
  · rw [ite_eq_left eq, eq]
    split
    · rw [star_one, one_mul, one_mul, evaluate_power h]
    rw [ext.1, one_mul, evaluate_power h]
  rw [ite_eq_right eq, Nat.cast_zero]
  apply (test h).1
  rw [mul_pow, power, mul_one]
  split_ifs <;> try omega
  · rw [one_mul, ← star_pow]
    exact fun e => ext.2 (star_injective (e.trans (star_one _).symm))
  rw [star_one, mul_one]
  exact ext.2

variable {G : Type u} [Fintype G] {A : G → ℂ} {s : G → Bool}

theorem Fits.crossings (h : IsPrimitiveRoot ξ 105) (fits : Fits ξ W (rowBag A))
    (bound : ∀ i, W i < 210) (half : Halves 4 s) :
    ∃ t, Halves 4 t ∧ crossing (evaluate ξ) A s = score W t := by
  obtain ⟨a, z, ha, hz, eq⟩ := fits
  obtain ⟨t, halves, same⟩ := half.transfer eq (evaluate ξ)
  refine ⟨t, halves, same.trans ?_⟩
  rw [crossing, score, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  · exact Nat.cast_zero.symm
  exact edge_value h hz ha (bound i) (bound j)

end ConductorDescent.SmallNorm.Eight
