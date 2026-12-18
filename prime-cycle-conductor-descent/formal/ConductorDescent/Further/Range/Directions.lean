module

public import ConductorDescent.Basic.LabelSets
public import ConductorDescent.Further.Range.Labels

/-!
# Within-row directions and the products outside them

Both correcting letters belong to the fixed set. The count outside
it takes multiplicity into account.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

/-- Number of ordered pairs of different labels. -/
@[expose]
def pairs (h : ℕ) : ℕ := h * (h - 1)

theorem pairs_mono (le : j ≤ h) : pairs j ≤ pairs h :=
  Nat.mul_le_mul le (Nat.sub_le_sub_right le 1)

/-- All directions from two complete blocks on the same row. -/
@[expose]
noncomputable def fixed (S T : Finset ℂ) : Finset ℂ :=
  insert 1 (ratios S ∪ ratios T)

theorem fixed_one : (1 : ℂ) ∈ fixed S T := mem_insert_self _ _

theorem ratios_card (S : Finset ℂ) : (ratios S).card ≤ pairs S.card := by
  refine card_image_le.trans ?_
  rw [offDiag_card, pairs, Nat.mul_sub, mul_one]

theorem fixed_card (u : S.card ≤ h) (v : T.card ≤ j) :
    (fixed S T).card ≤ pairs h + pairs j + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
    (Nat.add_le_add ((ratios_card S).trans (pairs_mono u))
      ((ratios_card T).trans (pairs_mono v)))))

theorem ordinary (hk : k ≠ 0) {x y : ℂ} (hy : y ∈ roots k)
    (u : x ^ d ∈ S) (v : y ^ d ∈ S) (one : (1 : ℂ) ∈ F) (sub : ratios S ⊆ F) :
    (x * star y) ^ d ∈ F := by
  rw [star_eq_inv hk hy, ← div_eq_mul_inv, div_pow]
  by_cases eq : x ^ d = y ^ d
  · rwa [eq, div_self (pow_ne_zero d (letter_ne_zero hk hy))]
  exact sub (mem_image.mpr ⟨(x ^ d, y ^ d), mem_offDiag.mpr ⟨u, v, eq⟩, rfl⟩)

/-- Number of entries whose power lies outside the fixed set. -/
@[expose]
noncomputable def outside (d : ℕ) (F : Finset ℂ) (X : Multiset ℂ) :=
  ((X.map (· ^ d)).filter (· ∉ F)).card

theorem outside_add (d : ℕ) (F : Finset ℂ) (X Y : Multiset ℂ) :
    outside d F (X + Y) = outside d F X + outside d F Y := by
  rw [outside, Multiset.map_add, Multiset.filter_add, Multiset.card_add]
  rfl

theorem new_card (d : ℕ) (F : Finset ℂ) (X : Multiset ℂ) :
    (powerImage d X \ F).card ≤ outside d F X := by
  have eq : powerImage d X \ F = ((X.map (· ^ d)).filter (· ∉ F)).toFinset := by
    ext
    simp [powerImage]
  rw [eq]
  exact Multiset.toFinset_card_le _

theorem image_card (d : ℕ) (F : Finset ℂ) (X : Multiset ℂ) :
    (powerImage d X).card ≤ F.card + outside d F X := by
  have cap := card_le_card (inter_subset_right (s₁ := powerImage d X) (s₂ := F))
  have := card_sdiff_add_card_inter (powerImage d X) F
  have := new_card d F X
  omega


end ConductorDescent.Further.Range
