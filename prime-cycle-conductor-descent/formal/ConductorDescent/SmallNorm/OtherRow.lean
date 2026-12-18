module

public import ConductorDescent.SmallNorm.Confined
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.InverseCounts
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# A row with only one block length

Suppose that the first row has constant thirty-fifth power. At a
nonidentity ratio the second row alone supplies all products. Assume the lag
splits into pentagons and seven-cycles and the second row has fewer
than five block directions at each such ratio.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k m n r s : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {p : Fin n → ℕ} {a : Fin n → ℂ} {z : ℂ} {t : G}

omit [Group G] [Fintype G] in
theorem Confined.base (same : Confined m A) (hk : 0 < k) (row : IsRow k A) (x y : G) :
    (A x * star (A y)) ^ m = 1 := by
  rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow, same x y,
    div_self (pow_ne_zero m (letter_ne_zero hk.ne' (row y)))]

theorem Confined.empty (same : Confined m A) (hk : 0 < k) (row : IsRow k A)
    (ne : z ≠ 1) (t : G) : powerCount m z (products t A) = 0 := by
  rw [products, powerCount_row]
  exact sum_eq_zero fun x _ => ite_eq_right ((same.base hk row x _).trans_ne ne.symm)

private theorem supplies (hk : 0 < k) (hA : IsRow k A) (same : Confined m A)
    (rp : r.Prime) (dv : r ∣ m) (ne : z ^ m ≠ 1)
    (sub : cycleBag r z ≤ rowBag (correctedList A B t)) :
    (cycleBag r z).toFinset ⊆ contributions B t r z := by
  intro u hu
  have hit := Multiset.mem_toFinset.mp hu
  have diff : u ^ m ≠ 1 := by
    obtain ⟨i, eq⟩ := dv
    rw [eq, pow_mul, cycle_power rp hit, ← pow_mul, ← eq]
    exact ne
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le sub hit)
  rcases i with (_ | x) | (_ | x)
  · exact (diff (one_pow _)).elim
  · exact (diff (same.base hk hA x _)).elim
  · exact (diff (one_pow _)).elim
  exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hit⟩, rfl⟩

private theorem other_length (hk : 0 < k) (least : 5 = k.minFac)
    (hA : IsRow k A) (hB : IsRow k B) (same : Confined 35 A)
    (R : IndexedBlocks 35 B p a) (all : ∀ i, p i = s)
    (few : ∀ h, NontrivialRatio h → (directions 35 a h).card < 5)
    (rp : r.Prime) (ok : r = 5 ∨ r = 7) (hz : z ∈ roots k)
    (ne : z ^ 35 ≠ 1) (sub : cycleBag r z ≤ rowBag (correctedList A B t)) : r = s := by
  by_contra different
  have dv : r ∣ 35 := by rcases ok with rfl | rfl <;> decide
  have free : z ^ r ∉ lines 35 p a r (z ^ 35) := by
    rw [lines_empty R.nz ne (fun i _ hi _ => (different (hi.symm.trans (all i))).elim)]
    exact notMem_empty _
  have low := (card_le_card (supplies hk hA same rp dv ne sub)).trans
    (R.few_contributions hk hB rp dv t free)
  rw [Multiset.toFinset_card_of_nodup (full_block rp (letter_ne_zero hk.ne' hz)).1,
    card_cycleBag] at low
  have hi := low.trans_lt (allowance_le.trans_lt
    (few _ (nontrivial_ratio hk least (letter_pow hz) ne)))
  omega

/-- Every nonbase count is a multiple of the common block length. -/
theorem other_counts (hk : 0 < k) (least : 5 = k.minFac)
    (hA : IsRow k A) (hB : IsRow k B) (same : Confined 35 A)
    (R : IndexedBlocks 35 B p a) (all : ∀ i, p i = s)
    (few : ∀ h, NontrivialRatio h → (directions 35 a h).card < 5)
    (lag : LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t)))
    (ne : z ≠ 1) : s ∣ powerCount 35 z (products t B) := by
  have point (X : Multiset ℂ) (sub : X ≤ rowBag (correctedList A B t))
      (len : LengthCycles k (fun i => i = 5 ∨ i = 7) X) : s ∣ powerCount 35 z X := by
    induction len with
    | nil => simp [powerCount]
    | cons r u rp _ hu ok _ ih =>
      rw [powerCount_add]
      refine dvd_add ?_ (ih (le_add_self.trans sub))
      have dv : r ∣ 35 := by rcases ok with rfl | rfl <;> decide
      by_cases base : u ^ 35 = 1
      · have zero : powerCount 35 z (cycleBag r u) = 0 := by
          rw [powerCount, cycle_repeat rp dv, Multiset.count_replicate, base, ite_eq_right ne.symm]
        rw [zero]
        exact dvd_zero _
      have eq := other_length hk least hA hB same R all few rp ok hu base (le_self_add.trans sub)
      rcases count_collapsed rp dv u z with h | h <;> rw [h] <;> simp [eq]
  have h := point _ le_rfl lag
  rwa [away_count ne, same.empty hk hA ne, zero_add] at h

end ConductorDescent.SmallNorm
