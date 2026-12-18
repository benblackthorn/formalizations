module

public import ConductorDescent.SmallNorm.Confined
public import ConductorDescent.Statements.PowerCounts
import ConductorDescent.SmallNorm.SeventeenFrobenius
import ConductorDescent.SmallNorm.PowerPeriods

/-!
# Three copies of each nonzero fifth difference

Translate the seventh powers to fifth roots, and record exponents
in the field of five elements. Three copies of every nonzero
difference make the sum of squares of the differences zero.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

private theorem fifth_eq (i j : ℕ) :
    (i : ZMod 5) = (j : ZMod 5) ↔ root 5 ^ i = root 5 ^ j := by
  have prim := root_primitive 5 (by decide)
  rw [ZMod.natCast_eq_natCast_iff', pow_eq_pow_mod i prim.pow_eq_one,
    pow_eq_pow_mod j prim.pow_eq_one]
  exact ⟨fun h => congrArg (root 5 ^ ·) h, prim.pow_inj (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide))⟩

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A : G → ℂ}

private theorem digits (hk : 0 < k) (row : IsRow k A) (same : Confined 35 A) :
    ∃ f : G → ZMod 5, ∀ t (d : ZMod 5),
      (univ.filter fun x => f x - f (x * t) = d).card =
        powerCount 7 (root 5 ^ d.val) (products t A) := by
  have nz (x : G) := pow_ne_zero 7 (letter_ne_zero hk.ne' (row x))
  have high (x : G) : (A x ^ 7 / A 1 ^ 7) ^ 5 = 1 := by
    rw [div_pow, ← pow_mul, ← pow_mul, same x 1,
      div_self (pow_ne_zero _ (letter_ne_zero hk.ne' (row 1)))]
  have prim := root_primitive 5 (by decide)
  choose i _ power using fun x => prim.eq_pow_of_pow_eq_one (high x)
  refine ⟨fun x => ↑(i x), ?_⟩
  intro t d
  rw [products, power_sites]
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  rw [sub_eq_iff_eq_add, ← ZMod.natCast_zmod_val d, ← Nat.cast_add, fifth_eq,
    pow_add, power, power, ← div_eq_iff (div_ne_zero (nz _) (nz _)),
    div_div_div_cancel_right₀ (nz 1), ZMod.natCast_zmod_val, star_eq_inv hk.ne' (row _),
    ← div_eq_mul_inv, div_pow]

private theorem squares (f : G → ZMod 5)
    (count : ∀ t, t ≠ 1 → ∀ d : ZMod 5, d ≠ 0 →
      (univ.filter fun x => f x - f (x * t) = d).card = 3)
    (t : G) : ∑ x, (f x - f (x * t)) ^ 2 = 0 := by
  by_cases e : t = 1
  · simp [e]
  have mem (x : G) (_ : x ∈ univ) : f x - f (x * t) ∈ univ := mem_univ _
  rw [← sum_fiberwise_of_maps_to' mem (fun d : ZMod 5 => d ^ 2)]
  have total : (∑ d : ZMod 5, (3 : ℕ) • (d ^ 2)) = 0 := by decide
  apply Eq.trans _ total
  apply sum_congr rfl
  intro d _
  rw [sum_const]
  by_cases z : d = 0
  · simp [z]
  rw [count t e d z]

/-- No such row exists on a group of order seventeen. -/
theorem exclude_fifth_differences (hk : 0 < k) (size : Fintype.card G = 17)
    (row : IsRow k A) (same : Confined 35 A)
    (counts : ∀ t, t ≠ 1 → ∀ z ∈ roots 5, z ≠ 1 → powerCount 7 z (products t A) = 3) :
    False := by
  obtain ⟨f, rule⟩ := digits hk row same
  have count (t : G) (ne : t ≠ 1) (d : ZMod 5) (diff : d ≠ 0) :
      (univ.filter fun x => f x - f (x * t) = d).card = 3 := by
    rw [rule]
    apply counts t ne _ (letter_pow (root_primitive 5 (by decide)).pow_eq_one)
    intro one
    have h := (fifth_eq d.val 0).mpr (one.trans (pow_zero _).symm)
    exact diff (by simpa using h)
  have all := constant_seventeen size f (squares f count)
  let : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  have hit := count t ne 1 (by decide)
  simp [all _ (1 : G), show (0 : ZMod 5) ≠ 1 by decide] at hit

end ConductorDescent.SmallNorm
