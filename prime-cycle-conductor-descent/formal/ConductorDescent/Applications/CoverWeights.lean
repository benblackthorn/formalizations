module

public import ConductorDescent.Applications.CoverReader
public import ConductorDescent.Applications.DifferenceSets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Recovering the subsets from their recorded bits

A 29-bit record only needs to specify the bits in positions
zero through twenty-eight. Complementing and erasing one
site are then ordinary bitwise operations.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

/-- Bit membership on the time group. -/
@[expose]
def Mask (M : ℕ) (S : Finset (ZMod 29)) : Prop :=
  ∀ x : ZMod 29, M.testBit x.val = true ↔ x ∈ S

variable {M : ℕ} {S T : Finset (ZMod 29)}

theorem tally {f : ℕ → Bool} (h : ∀ x : ZMod 29, f x.val = true ↔ x ∈ S) :
    weight f 29 = S.card := by
  have he (n : ℕ) : weight f n = ∑ i ∈ Finset.range n, if f i then 1 else 0 := by
    induction n with
    | zero => simp [weight]
    | succ n ih => rw [weight, Finset.sum_range_succ, ih]
  rw [he, ← Finset.card_filter]
  symm
  apply card_bij' (fun (x : ZMod 29) _ => x.val) (fun (i : ℕ) _ => (↑i : ZMod 29))
  · exact fun x hx => mem_filter.mpr ⟨mem_range.mpr x.val_lt, (h x).mpr hx⟩
  · intro i hi
    obtain ⟨hl, hv⟩ := mem_filter.mp hi
    apply (h _).mp
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hl)]
  · exact fun x _ => ZMod.natCast_zmod_val x
  intro i hi
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1)]

theorem Mask.insert (h : Mask M S) (x : ZMod 29) :
    Mask (M ||| 2 ^ x.val) (insert x S) := by
  intro i
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, h i, (ZMod.val_injective 29).eq_iff, mem_insert]
  rw [or_comm]
  exact or_congr eq_comm Iff.rfl

theorem initial (z : ZMod 29) : Mask (3 ||| 2 ^ z.val) {0, 1, z} := by
  rw [show ({0, 1, z} : Finset (ZMod 29)) = insert z {0, 1} by
    ext; simp only [mem_insert, mem_singleton]; tauto]
  apply Mask.insert
  intro i
  change (2 ^ (0 : ZMod 29).val ||| 2 ^ (1 : ZMod 29).val : ℕ).testBit _ = true ↔ _
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    (ZMod.val_injective 29).eq_iff, mem_insert, mem_singleton]
  exact or_congr eq_comm eq_comm

theorem Mask.erase (h : Mask M S) {x : ZMod 29} (hx : x ∈ S) :
    Mask (M ^^^ 2 ^ x.val) (S.erase x) := by
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow, mem_erase]
  by_cases he : i = x
  · subst i
    simp [(h x).mpr hx]
  simpa only [show x.val ≠ i.val from (ZMod.val_injective _).ne (Ne.symm he),
    decide_false, Bool.xor_false, he, ne_eq, not_false_eq_true, true_and] using h i

theorem outside (h : Records M S T) : Mask (536870911 ^^^ M) (differenceSet S T)ᶜ := by
  intro i
  have hh : (536870911 : ℕ).testBit i.val = true :=
    (by decide : ∀ j : Fin 29, (536870911 : ℕ).testBit j.val = true) i
  rw [Nat.testBit_xor, hh, mem_compl]
  have he : M.testBit i.val = true ↔ i ∈ differenceSet S T := by
    simp only [h _, mem_differenceSet, (ZMod.val_injective 29).eq_iff]
  simp [← he]

end ConductorDescent.ThinProducts
