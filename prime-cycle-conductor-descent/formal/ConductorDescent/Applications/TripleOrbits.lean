module

public import ConductorDescent.Applications.TripleSeeds
public import ConductorDescent.Applications.OddDistinct
import Mathlib.Algebra.Field.ZMod

/-!
# Counting all retained dilates

Keep powers of two as long as the mask has not returned.
In a centred orbit the minimum membership word is unique.
This identifies even the short orbits without presuming a
particular list of stabilizers.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Masks retained at the k-th power of two. -/
@[expose]
def retained (k : ℕ) : ℕ :=
  DigitCheck.mask 12554 &&&
    flip (Plane.anyBit (fun j => fixed (2 ^ (j + 1) % 29)) k)

/-- Pairs of exponent and smallest-mask index that survive this test. -/
@[expose]
def orbitSlots : Finset ((_ : ℕ) × ℕ) :=
  (Finset.range 28).sigma fun k =>
    (Finset.range width).filter fun i => (retained k).testBit i

/-- Dilated candidate before translation. -/
@[expose]
def dilate (r : (_ : ℕ) × ℕ) : Part := pull (2 ^ r.1) 0 (seed r.2)

theorem orbit_count : orbitSlots.card = 350259 := by
  have he : total (fun k => pop (retained k)) 28 = 350259 := by decide +kernel
  rw [orbitSlots, Finset.card_sigma]
  simpa only [total_sum, pop_count] using he

variable {r s : (_ : ℕ) × ℕ} {S T : Part} {a b : ZMod 29}

theorem orbit_index (h : r ∈ orbitSlots) : r.2 < 12554 := by
  have he := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
  rw [retained, Nat.testBit_and, Bool.and_eq_true, DigitCheck.mask,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at he
  exact he.1

private theorem no_repeat (h : r ∈ orbitSlots) {k : ℕ} (hk : 0 < k) (hl : k ≤ r.1) :
    pull (2 ^ k) 0 (seed r.2) ≠ seed r.2 := by
  have hi := orbit_index h
  have hb := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
  rw [retained, Nat.testBit_and, Bool.and_eq_true, flip_bit (seed_width hi),
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Plane.anyBit_iff] at hb
  intro he
  apply hb.2
  refine ⟨k - 1, by omega, ?_⟩
  rw [Nat.sub_add_cancel hk, fixed_bit hi, ← ZMod.val_natCast, ZMod.natCast_zmod_val,
    Nat.cast_pow, Nat.cast_ofNat]
  exact he

theorem Tiny.origin (h : Tiny S) (ha : a ≠ 0)
    (hs : ∑ x ∈ S, x = 0) (ht : ∑ x ∈ T, x = 0) (he : pull a b S = T) :
    b = 0 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hx := pull_sum ha b S
  rw [hs, he, ht, mul_zero, zero_add] at hx
  have hn : (S.card : ZMod 29) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    unfold Tiny at h
    omega
  exact (mul_eq_zero.mp hx.symm).resolve_left hn

theorem Reduced.unique (hs : Reduced S) (ht : Reduced T)
    (ha : a ≠ 0) (he : pull a b S = T) : S = T := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hb := hs.tiny.origin ha hs.center ht.center he
  subst b
  have h₁ := hs.least a ha
  rw [he] at h₁
  have h₂ := ht.least a⁻¹ (inv_ne_zero ha)
  have hh : pull a⁻¹ 0 T = S := by
    rw [← he, pull_twice, mul_zero, add_zero, mul_inv_cancel₀ ha, pull_id]
  rw [hh] at h₂
  exact index_inj (le_antisymm h₁ h₂)

theorem dilate_tiny (hr : r ∈ orbitSlots) : Tiny (dilate r) := by
  unfold Tiny dilate
  rw [pull_card (power_ne _)]
  exact (seed_reduced (orbit_index hr)).tiny

theorem dilate_center (hr : r ∈ orbitSlots) : ∑ x ∈ dilate r, x = 0 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have he := pull_sum (power_ne r.1) 0 (seed r.2)
  rw [(seed_reduced (orbit_index hr)).center, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (power_ne _)

private theorem compare_steps (hs : s ∈ orbitSlots) (he : dilate r = dilate s) (hi : r.2 = s.2) :
    s.1 ≤ r.1 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  by_contra! hn
  apply no_repeat hs (k := s.1 - r.1) (by omega) (by omega)
  have hh := congrArg (pull ((2 : ZMod 29) ^ r.1)⁻¹ 0) he
  unfold dilate at hh
  simp only [pull_twice, mul_zero, zero_add, mul_inv_cancel₀ (power_ne _), pull_id, hi] at hh
  have ht : (2 : ZMod 29) ≠ 0 := by simpa using power_ne 1
  rw [pow_sub₀ _ ht hn.le]
  exact hh.symm

theorem dilate_inj (hr : r ∈ orbitSlots) (hs : s ∈ orbitSlots) (he : dilate r = dilate s) :
    r = s := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hh := congrArg (pull ((2 : ZMod 29) ^ s.1)⁻¹ 0) he
  unfold dilate at hh
  simp only [pull_twice, mul_zero, zero_add, mul_inv_cancel₀ (power_ne _), pull_id] at hh
  have hi := seed_inj (orbit_index hr) (orbit_index hs)
    ((seed_reduced (orbit_index hr)).unique (seed_reduced (orbit_index hs))
      (mul_ne_zero (power_ne _) (inv_ne_zero (power_ne _))) hh)
  have hj := le_antisymm (compare_steps hr he.symm hi.symm) (compare_steps hs he hi)
  exact Sigma.ext hj (heq_of_eq hi)

end ConductorDescent.Triples
