module

public import ConductorDescent.NineMotion.Unequal.Residual.Blocks
import Mathlib.Tactic.Ring

/-!
# Support of a possible smaller product

An occupied lag with zero demand has multiplicity five, so the
two small masks are translates. Reflection in that lag then
preserves every multiplicity, in particular the active support.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open Triples Finset

/-- Multiplicity of a lag in a retained larger product. -/
@[expose]
def amount (i : ℕ) := differenceCount (result pages i).1 (result pages i).2

/-- A matching small product on a retained row. -/
structure Match (i : ℕ) (B A : Part) : Prop where
  index : i < 1381
  small : A.card = 5
  bounded : B.card ≤ 5
  large : (result pages i).2.card ≤ 10
  combined : ∀ t, 5 ∣ differenceCount B A t + amount i t

variable {i t r : ℕ} {B A : Part} {c : ZMod 29}

private theorem short_rows (i : ℕ) :
    (read (shortColumn 29) i, read (shortColumn 0) i) = result pages i := by
  rw [result]
  apply Prod.ext
  · change read (shortColumn 29) i = read (column pages 29) i
    ext x
    rw [mem_read, mem_read, (short_eq x.val_lt).1]
  change read (shortColumn 0) i = read (column pages 0) i
  ext x
  rw [mem_read, mem_read, (short_eq x.val_lt).2]

theorem atCount_bit (hi : i < 1381) (ht : t < 29) (hr : r < 32) :
    (atCount t r).testBit i = true ↔ amount i t = r := by
  rw [atCount, exactly_bit (cells_bound _ _ _ _) hr, and_iff_right hi, cells_tally _ _ _ ht,
    amount, ← short_rows]

private theorem Match.active_bit (h : Match i B A) (ht : t < 29) :
    (active t).testBit i = true ↔ 0 < differenceCount B A t ∧ differenceCount B A t < 5 := by
  have hg : amount i t ≤ 10 := by
    rw [amount, overlap]
    exact (card_filter_le _ _).trans h.large
  have hf : differenceCount B A t ≤ 5 := by
    rw [overlap]
    exact (card_filter_le _ _).trans h.small.le
  have hv := h.combined t
  rw [active, OddCatalog.small_eq, outside_bit, and_iff_right h.index, Nat.testBit_or,
    Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true, atCount_bit h.index ht (by decide),
    atCount_bit h.index ht (by decide), atCount_bit h.index ht (by decide)]
  omega

private theorem translate (ha : A.card = 5) (hb : B.card ≤ 5)
    (hc : differenceCount B A c = 5) : ∀ x, x ∈ B ↔ x-c ∈ A := by
  rw [overlap] at hc
  have h₁ : A.filter (fun a => a+c ∈ B) = A :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have h₂ : A.image (fun a => a+c) = B := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [← h₁] at hy
      exact (mem_filter.mp hy).2
    rw [card_image_of_injOn (fun x _ y _ he => add_right_cancel he), ha]
    exact hb
  intro x
  rw [← h₂, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_right]
  intro hx
  exact ⟨_, hx, sub_add_cancel x c⟩

private theorem symmetric (hc : ∀ x, x ∈ B ↔ x-c ∈ A) (z : ZMod 29) :
    differenceCount B A (2*c-z) = differenceCount B A z := by
  have le (t : ZMod 29) : differenceCount B A t ≤ differenceCount B A (2*c-t) := by
    apply card_le_card_of_injOn (fun p => (p.2+c, p.1-c))
    · intro p hp
      obtain ⟨⟨hb, ha⟩, he⟩ := mem_differenceFibre.mp hp
      exact mem_differenceFibre.mpr
        ⟨⟨(hc _).mpr (by rwa [add_sub_cancel_right]), (hc _).mp hb⟩, by
          change p.2+c-(p.1-c) = _
          rw [← he]
          ring⟩
    intro p _ q _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact Prod.ext (sub_left_inj.mp h₂) (add_right_cancel h₁)
  refine Nat.le_antisymm ?_ (le z)
  simpa only [sub_sub_cancel] using le (2*c-z)

theorem Match.in_support (h : Match i B A) (ht : t < 29)
    (hp : 0 < differenceCount B A t) : (allowed t).testBit i = true := by
  rw [allowed, OddCatalog.small_eq, Nat.testBit_or, Bool.or_eq_true]
  by_cases hh : differenceCount B A t < 5
  · exact .inl ((h.active_bit ht).mpr ⟨hp,hh⟩)
  have hm : differenceCount B A t ≤ 5 := by
    rw [overlap]
    exact (card_filter_le _ _).trans h.small.le
  have hs := symmetric (translate h.small h.bounded
    (show differenceCount B A t = 5 by omega))
  right
  rw [outside_bit, and_iff_right h.index, Plane.anyBit_iff]
  rintro ⟨j, hj, he⟩
  have hz : (((2*t+29-j)%29 : ℕ) : ZMod 29) = 2*(t : ZMod 29)-j := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      ZMod.natCast_self, add_zero]
  have hx : (active ((2*t+29-j)%29)).testBit i = (active j).testBit i := by
    rw [Bool.eq_iff_iff, h.active_bit (Nat.mod_lt _ (by decide)), h.active_bit hj, hz, hs]
  rw [Nat.testBit_xor, hx] at he
  cases ht' : (active j).testBit i <;> simp [ht'] at he

end ConductorDescent.NineMotion.Unequal
