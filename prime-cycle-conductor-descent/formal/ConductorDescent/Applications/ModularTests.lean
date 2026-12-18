module

public import ConductorDescent.Applications.ExponentDifferences
import Mathlib.Data.ZMod.Basic

/-!
# Low digits of a normalized pair

At order 5^a with a ≥ 2 every pentagon has constant low digit.
Each corrected count is therefore zero modulo five.
-/

public section

namespace ConductorDescent

variable {n : ℕ} {ζ : ℂ}

/-- Each low-digit test sums to zero modulo five on a vanishing list. -/
theorem low_digit_sum {ι : Type*} [Fintype ι]
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2))) (H : ZMod 5 → ZMod 5)
    (e : ι → ℕ) (hz : ∑ x, ζ ^ e x = 0) :
    ∑ x, H (e x) = 0 := by
  refine transfer_prime_power Nat.prime_five hζ (fun k => H k) ?_ ?_ e hz
  · intro k
    rw [residue_period (dvd_pow_self _ (Nat.succ_ne_zero (n + 1)))]
  · intro r _
    have hm : 5 ∣ 5 ^ (n + 1) := dvd_pow_self _ (Nat.succ_ne_zero n)
    simp only [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hm, zero_mul,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ZMod.natCast_self]

variable {G : Type*} [Fintype G]

/-- Corrected low-digit counts divisible by five in a single row. -/
@[expose]
def ModularRow (u : G → ZMod 5) : Prop :=
  ∀ d, (if (0 : ZMod 5) = d then 1 else 0) +
    (∑ x, if u x = d then 1 else 0 : ZMod 5) = 0

/-- The first digit of a completed row has zero counts modulo five. -/
theorem modular_row (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2)))
    {A : G → ℂ} (hs : rowSum A = -1) (e : G → ℕ) (he : ∀ x, A x = ζ ^ e x) :
    ModularRow (fun x => e x) := by
  intro d
  let H (x : ZMod 5) := if x = d then (1 : ZMod 5) else 0
  have h := transfer_row hs e he (fun k => H k) (low_digit_sum hζ H)
  rw [Nat.cast_zero] at h
  exact h

/-- Every nonzero residue occurs a multiple of five times. -/
theorem ModularRow.five_dvd {u : G → ZMod 5} (hu : ModularRow u)
    {d : ZMod 5} (hd : d ≠ 0) : 5 ∣ (Finset.univ.filter fun x => u x = d).card := by
  have hm := hu d
  rw [ite_eq_right (Ne.symm hd), zero_add, Finset.sum_boole] at hm
  exact (ZMod.natCast_eq_zero_iff _ _).mp hm

/-- The correction by one forces digit zero to occur. -/
theorem ModularRow.zero_mem {u : G → ZMod 5} (hu : ModularRow u) :
    0 ∈ Finset.univ.image u := by
  by_contra hn
  have h (x : G) : u x ≠ 0 :=
    fun hx => hn (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
  have hz := hu 0
  simp [h] at hz
  exact (by decide : (1 : ZMod 5) ≠ 0) hz

variable [Group G]

/-- Low-digit conditions, including the two corrections at each nonidentity lag. -/
@[expose]
def ModularCounts (u v : G → ZMod 5) : Prop :=
  ModularRow u ∧ ModularRow v ∧
    ∀ t, t ≠ 1 → ∀ d,
      (if (0 : ZMod 5) = d then 2 else 0) +
      (∑ x, if u x - u (x * t) = d then 1 else 0 : ZMod 5) +
      (∑ x, if v x - v (x * t) = d then 1 else 0 : ZMod 5) = 0

/-- A normalized pair passes every corrected count test on its low digits. -/
theorem modular_counts (hζ : IsPrimitiveRoot ζ (5 ^ (n + 2))) {A B : G → ℂ}
    (h : (A, B) ∈ normalizedPairs (5 ^ (n + 2)) G)
    (e f : G → Fin (5 ^ (n + 2))) (he : ∀ x, A x = ζ ^ (e x).val)
    (hf : ∀ x, B x = ζ ^ (f x).val) :
    ModularCounts (fun x => (e x).val) (fun x => (f x).val) := by
  refine ⟨modular_row hζ h.2.1 _ he, modular_row hζ h.2.2 _ hf, ?_⟩
  intro t ht d
  let H (x : ZMod 5) := if x = d then (1 : ZMod 5) else 0
  have hm : 5 ∣ 5 ^ (n + 2) := dvd_pow_self _ (Nat.succ_ne_zero (n + 1))
  have hl := transfer_lag hζ e f he hf (h.1.2.2 t ht) (fun k => H k) (low_digit_sum hζ H)
  simp only [Nat.cast_zero, cast_difference hm] at hl
  rw [add_add_add_comm, ← add_assoc] at hl
  have hz : H 0 + H 0 = if (0 : ZMod 5) = d then 2 else 0 := by
    unfold H
    split <;> decide
  rw [hz] at hl
  exact hl

end ConductorDescent
