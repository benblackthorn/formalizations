module

public import ConductorDescent.Statements.Pairs
public import ConductorDescent.Applications.ShiftEnergy
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.TwoJumps
import Mathlib.Data.ZMod.Basic

/-!
# Reading a principal sum from two inventory changes

If a row has length congruent to negative one modulo the order of a shift,
the weighted change of inventory is the negative of that shift. When just
two multiplicities change by one, this determines their relative positions
and hence the phase of the row sum.
-/

public section

namespace ConductorDescent

variable {k : ℕ} [NeZero k] {ζ : ℂ}

/-- Reading exponent residues at the primitive root respects addition. -/
theorem digit_power_add (hζ : IsPrimitiveRoot ζ k) (a b : ZMod k) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]

/-- The primitive root separates all exponent residues. -/
theorem digit_power_injective (hζ : IsPrimitiveRoot ζ k) :
    Function.Injective (fun x : ZMod k => ζ ^ x.val) :=
  fun x y h => ZMod.val_injective k (hζ.pow_inj x.val_lt y.val_lt h)

variable {G : Type*} [Fintype G]

private theorem weighted_change (e : G → ZMod k) (d : ZMod k)
    (hc : ((Fintype.card G : ZMod k) + 1) * d = 0) :
    ∑ z, (inventoryChange e d z : ZMod k) * z = -d := by
  rw [add_mul, one_mul] at hc
  rw [inventory_pairing e d (fun z => z)]
  simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact eq_neg_of_add_eq_zero_left hc

private theorem phase_of_two_changes (hζ : IsPrimitiveRoot ζ k) (e : G → ZMod k)
    {d : ZMod k} (hd : d ≠ 0) (hc : ((Fintype.card G : ZMod k) + 1) * d = 0)
    {a b : ZMod k} (h : ∀ z, inventoryChange e d z =
      (if z = a then 1 else 0) - (if z = b then 1 else 0)) :
    ∑ x, ζ ^ (e x).val = -(ζ ^ a.val) := by
  have hweight := weighted_change e d hc
  have hsum := inventory_pairing e d (fun z => ζ ^ z.val)
  simp only [h, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Fintype.sum_ite_eq'] at hweight hsum
  have hpos : b = a + d := by
    have : b - a = d := by rw [← neg_sub, hweight, neg_neg]
    rw [add_comm, ← this, sub_add_cancel]
  have hne : ζ ^ d.val ≠ 1 := by
    intro he
    exact hd (digit_power_injective hζ (by simpa using he))
  rw [hpos] at hsum
  simp_rw [digit_power_add hζ] at hsum
  rw [← Finset.sum_mul] at hsum
  apply (mul_left_inj' (sub_ne_zero.mpr hne)).mp
  rw [mul_sub, mul_one, ← hsum]
  ring

/-- A nonzero shift of order dividing the completed length costs at least
two in the sum of squares. At equality the principal is the negative of a
letter of the alphabet. -/
theorem principal_of_minimal_energy (hζ : IsPrimitiveRoot ζ k) (e : G → ZMod k)
    {d : ZMod k} (hd : d ≠ 0) (hc : ((Fintype.card G : ZMod k) + 1) * d = 0) :
    2 ≤ ∑ z, inventoryChange e d z ^ 2 ∧
    ((∑ z, inventoryChange e d z ^ 2) = 2 →
      ∃ c ∈ roots k, (∑ x, ζ ^ (e x).val) = -c) := by
  have hn : ∃ z, inventoryChange e d z ≠ 0 := by
    by_contra! h
    have hw := weighted_change e d hc
    simp [h, hd] at hw
  obtain ⟨hl, he⟩ := two_jumps _ (inventory_sum_zero e d) hn
  refine ⟨hl, fun h => ?_⟩
  obtain ⟨a, b, hab⟩ := he h
  refine ⟨ζ ^ a.val, ?_, phase_of_two_changes hζ e hd hc hab⟩
  change (ζ ^ a.val) ^ k = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

end ConductorDescent
