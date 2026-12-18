module

public import ConductorDescent.Applications.ModularTests
import Mathlib.Data.ZMod.Basic

/-!
# The carry in a directed difference

The second digits of the exponents of a vanishing sum add to zero modulo
five. In a list of differences the second digits at the endpoints cancel.
Only the borrows from the low digits remain.
-/

public section

namespace ConductorDescent

variable {n : ℕ} {ζ : ℂ}

private theorem second_digit_sum {ι : Type*} [Fintype ι]
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2))) (e : ι → ℕ) (hz : ∑ x, ζ ^ e x = 0) :
    ∑ x, ((e x / 5 : ℕ) : ZMod 5) = 0 := by
  refine transfer_prime_power Nat.prime_five hζ (fun k => ((k / 5 : ℕ) : ZMod 5)) ?_ ?_ e hz
  · intro k
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast]
    have hq : 25 ∣ 5 ^ (n + 2) := by rw [pow_add]; exact dvd_mul_left _ _
    have h := Nat.mod_mod_of_dvd k hq
    change k % 5 ^ (n + 2) / 5 % 5 = k / 5 % 5
    omega
  · intro r _
    have h : ∑ j : Fin 5, (j.val : ZMod 5) = 0 := by decide
    simp only [pow_succ' 5 n, mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 5),
      Nat.cast_add, Nat.cast_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The borrow from the next higher digit when subtracting two low digits. -/
@[expose]
def borrow (a b : ZMod 5) : ZMod 5 := if a.val < b.val then 1 else 0

private theorem second_digit_difference {m : ℕ} (hm : 25 ∣ m) (x y : Fin m) :
    (((x.val + m - y.val) / 5 : ℕ) : ZMod 5) =
      ((x.val / 5 : ℕ) : ZMod 5) - ((y.val / 5 : ℕ) : ZMod 5) - borrow x.val y.val := by
  obtain ⟨k, rfl⟩ := hm
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, borrow, ZMod.val_natCast, ZMod.val_natCast]
  have h0 : (↑(5 * k : ℕ) : ZMod 5) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
  apply Eq.trans _ (show (↑(x.val / 5 : ℕ) : ZMod 5) + ↑(5 * k : ℕ) = _ by rw [h0, add_zero])
  split
  · rw [← Nat.cast_one (R := ZMod 5), ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)
  · rw [add_zero, ← Nat.cast_add, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega)

variable {G : Type*} [Group G] [Fintype G]

private theorem second_digit_telescope {m : ℕ} (hm : 25 ∣ m) (e : G → Fin m) (t : G) :
    (∑ x, ((((e x).val + m - (e (x * t)).val) / 5 : ℕ) : ZMod 5)) =
      -∑ x, borrow (e x).val (e (x * t)).val := by
  have ht := Equiv.sum_comp (Equiv.mulRight t) fun x => (((e x).val / 5 : ℕ) : ZMod 5)
  simp only [Equiv.coe_mulRight] at ht
  simp_rw [second_digit_difference hm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← ht, sub_self, zero_sub]

/-- The pooled count of low-digit borrows vanishes modulo five at every lag. -/
theorem pooled_borrow (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2))) {A B : G → ℂ}
    (h : (A, B) ∈ normalizedPairs (5 ^ (n + 2)) G)
    (e f : G → Fin (5 ^ (n + 2))) (he : ∀ x, A x = ζ ^ (e x).val)
    (hf : ∀ x, B x = ζ ^ (f x).val) (t : G) :
    (∑ x, borrow (e x).val (e (x * t)).val) +
      (∑ x, borrow (f x).val (f (x * t)).val) = 0 := by
  by_cases ht : t = 1
  · subst t
    simp [borrow]
  have hi := transfer_lag hζ e f he hf (h.1.2.2 t ht)
    (fun k => ((k / 5 : ℕ) : ZMod 5)) (second_digit_sum hζ)
  have hm : 25 ∣ 5 ^ (n + 2) := by rw [pow_add]; exact dvd_mul_left _ _
  simp only [Nat.zero_div, Nat.cast_zero, zero_add, second_digit_telescope hm] at hi
  rwa [← neg_add, neg_eq_zero] at hi

end ConductorDescent
