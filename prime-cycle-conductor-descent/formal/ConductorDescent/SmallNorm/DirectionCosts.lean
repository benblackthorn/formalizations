module

public import ConductorDescent.SmallNorm.BlockEdges
import ConductorDescent.SmallNorm.SeparatedEntries
import ConductorDescent.SmallNorm.CosetPowers
import ConductorDescent.Interval.PowerImages
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# The cost of a pentagon-to-triangle direction

The companion is a row of fifteenth roots. At a nonidentity shift
with at most five nonidentity ratio labels, the products in each
nonbase class sum to zero. The selected products have distinct
cubes and distinct fifth powers, so each needs at least three
places in its class.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

open Boundary ConductorDescent.Interval Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {a : Fin 3 → ℂ}
  {k : ℕ} {i : Fin 3} {t : G} {K : Finset (Fin 3 × Fin 3)}

/-- The projected ratio of two block labels. -/
@[expose]
noncomputable def ratio (a : Fin 3 → ℂ) (e : Fin 3 × Fin 3) : ℂ :=
  a e.1 ^ 15 / a e.2 ^ 15

omit [Group G] [Fintype G] in
theorem ratio_value (hk : 0 < k) (row : IsRow k A) (L : IndexedBlocks 15 A lengths a)
    (x y : G) : (A x * star (A y)) ^ 15 = ratio a (L.site x, L.site y) := by
  rw [star_eq_inv hk.ne' (row y), ← div_eq_mul_inv, div_pow, L.powered, L.powered]
  rfl

omit [Group G] [Fintype G] in
theorem ratio_diag (L : IndexedBlocks 15 A lengths a) (i : Fin 3) : ratio a (i, i) = 1 :=
  div_self (pow_ne_zero _ (L.nz _))

private theorem legal_products (hk : 0 < k) (row : IsRow k A)
    (L : IndexedBlocks 15 A lengths a) (second : IsRow 15 B)
    (cover : ∀ x, L.site x ≠ L.site (x * t) → (L.site x, L.site (x * t)) ∈ K)
    (small : (K.image (ratio a)).card ≤ 5) :
    (powerImage 15 (rowBag (correctedList A B t))).card ≤ 6 := by
  apply le_trans _ ((card_insert_le 1 (K.image (ratio a))).trans (Nat.succ_le_succ small))
  apply card_le_card
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hv
  apply mem_insert.mpr
  rcases j with (_ | x) | (_ | x)
  · exact .inl (one_pow _)
  · rw [show correctedList A B t (.inl (some x)) = A x * star (A (x * t)) from rfl,
      ratio_value hk row L]
    by_cases same : L.site x = L.site (x * t)
    · exact .inl (by rw [same, ratio_diag L])
    exact .inr (mem_image.mpr ⟨_, cover x same, rfl⟩)
  · exact .inl (one_pow _)
  left
  change (B x * star (B (x * t))) ^ 15 = 1
  rw [mul_pow, ← star_pow, show B x ^ 15 = 1 from second x,
    show B (x * t) ^ 15 = 1 from second _, star_one, mul_one]

private theorem isolated (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (second : IsRow 15 B) (ne : t ≠ 1) {b : ℂ} (out : b ≠ 1)
    (few : (powerImage 15 (rowBag (correctedList A B t))).card ≤ 6) :
    ∑ x ∈ univ.filter (fun x => (A x * star (A (x * t))) ^ 15 = b),
      A x * star (A (x * t)) = 0 := by
  have hit := fifteen_coset_zero ho (letters_rowBag _
    (corrected_row (P := (A, B)) pair.1 pair.2.1 t)) (corrected_zero pair ne) few b
  rw [rowBag, Multiset.map_map] at hit
  let f (z : ℂ) := if z ^ 15 = b then z else 0
  change (∑ j, f (correctedList A B t j)) = 0 at hit
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at hit
  have z1 : f 1 = 0 := ite_eq_right ((one_pow _).trans_ne out.symm)
  have z2 (x) : f (B x * star (B (x * t))) = 0 := by
    apply ite_eq_right
    rw [mul_pow, ← star_pow, show B x ^ 15 = 1 from second x,
      show B (x * t) ^ 15 = 1 from second _, star_one, mul_one]
    exact out.symm
  change f 1 + (∑ x, f (A x * star (A (x * t)))) +
    (f 1 + ∑ x, f (B x * star (B (x * t)))) = 0 at hit
  simp only [z1, z2, sum_const_zero, zero_add, add_zero] at hit
  rw [sum_filter]
  exact hit

private theorem separated (hk : 0 < k) (row : IsRow k A)
    (L : IndexedBlocks 15 A lengths a) (tri : i ≠ 2) (t : G) :
    Set.InjOn (fun x => (A x * star (A (x * t))) ^ 3) (edges L t 2 i) ∧
    Set.InjOn (fun x => (A x * star (A (x * t))) ^ 5) (edges L t 2 i) := by
  have len : lengths i = 3 := by fin_cases i <;> first | rfl | contradiction
  have left {x} (hx : x ∈ edges L t 2 i) : A x ^ 5 = a 2 ^ 5 :=
    L.fixed _ 2 (mem_filter.mp hx).2.1
  have right {x} (hx : x ∈ edges L t 2 i) : A (x * t) ^ 3 = a i ^ 3 := by
    rw [← len]
    exact L.fixed _ _ (mem_filter.mp hx).2.2
  constructor
  · intro x hx y hy same
    change x ∈ edges L t 2 i at hx
    change y ∈ edges L t 2 i at hy
    simp only [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow,
      right hx, right hy] at same
    apply L.injective x y ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
    exact equal_powers (by decide : Nat.Coprime 5 3) (by decide)
      ((left hx).trans (left hy).symm) ((div_left_inj₀ (pow_ne_zero _ (L.nz _))).mp same)
  intro x hx y hy same
  change x ∈ edges L t 2 i at hx
  change y ∈ edges L t 2 i at hy
  simp only [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow, left hx, left hy] at same
  have eq := congrArg Inv.inv same
  simp only [inv_div] at eq
  apply mul_right_cancel (b := t)
  apply L.injective _ _ ((mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  exact equal_powers (by decide : Nat.Coprime 3 5) (by decide)
    ((right hx).trans (right hy).symm) ((div_left_inj₀ (pow_ne_zero _ (L.nz _))).mp eq)

theorem edge_cost (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (L : IndexedBlocks 15 A lengths a) (second : IsRow 15 B) (ne : t ≠ 1)
    (tri : i ≠ 2) (out : ratio a (2, i) ≠ 1)
    (cover : ∀ x, L.site x ≠ L.site (x * t) → (L.site x, L.site (x * t)) ∈ K)
    (small : (K.image (ratio a)).card ≤ 5) :
    3 * (edges L t 2 i).card ≤ powerCount 15 (ratio a (2, i)) (products t A) := by
  have few := legal_products ho.pos pair.1 L second cover small
  have van := isolated ho pair second ne out few
  obtain ⟨l, r⟩ := separated ho.pos pair.1 L tri t
  rw [products, powerCount_row, ← card_filter]
  apply separated_fraction _ _ _ _ van l r
  · intro x hx
    obtain ⟨p, q⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [ratio_value ho.pos pair.1 L, p, q]⟩
  · exact fun x => letter_ne_zero ho.pos.ne'
      (letter_product_star (pair.1 x) (pair.1 _))
  exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

end ConductorDescent.SmallNorm.Time.Eleven
