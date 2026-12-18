module

import ConductorDescent.Basic.LabelSets
public import ConductorDescent.SmallNorm.DirectionCosts
import ConductorDescent.SmallNorm.BlockFamilies
import ConductorDescent.Interval.PowerImages

/-!
# Confinement of the first row at order eleven

If all six directions had different ratio labels, a nonidentity
shift missing the direction from the first triangle to the second
would give a nonempty separated class, impossible by its cost.
Thus each shift has at most five nonidentity ratio labels.

Over all shifts a fixed nonbase class needs at least 45 places if
it contains a direction from the pentagon to either triangle.
Swapping endpoints doubles that demand, while at least three
sites, including the starting site, share its label.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

open Boundary ConductorDescent.Interval Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {a : Fin 3 → ℂ}
  {k : ℕ} {i : Fin 3} {t : G}

omit [Group G] [Fintype G] in
private theorem nonbase (L : IndexedBlocks 15 A lengths a)
    (inj : Set.InjOn (ratio a) tripleEdges) (tri : i ≠ 2) : ratio a (2, i) ≠ 1 := by
  intro eq
  have same : a 2 ^ 15 = a i ^ 15 := (div_eq_one_iff_eq (pow_ne_zero _ (L.nz i))).mp eq
  have swap : ratio a (i, 2) = ratio a (2, i) := by simp only [ratio, same]
  exact tri (congrArg Prod.fst (inj (mem_tripleEdges tri) (mem_tripleEdges tri.symm) swap))

private theorem few_directions (ho : Odd k) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (L : IndexedBlocks 15 A lengths a)
    (second : IsRow 15 B) : (tripleEdges.image (ratio a)).card ≤ 5 := by
  by_contra! many
  have inj : Set.InjOn (ratio a) tripleEdges := card_image_iff.mp
    (Nat.le_antisymm card_image_le ((by decide : tripleEdges.card = 6).trans_le many))
  obtain ⟨t, ne, miss, i, tri, pos⟩ := missing_direction size L
  have out := nonbase L inj tri
  have cover (x) (change : L.site x ≠ L.site (x * t)) :
      (L.site x, L.site (x * t)) ∈ tripleEdges.erase (0, 1) := by
    refine mem_erase.mpr ⟨?_, mem_tripleEdges change⟩
    intro bad
    have mem : x ∈ edges L t 0 1 := mem_filter.mpr
      ⟨mem_univ _, congrArg Prod.fst bad, congrArg Prod.snd bad⟩
    exact (card_pos.mpr ⟨_, mem⟩).ne' miss
  have cost := edge_cost ho pair L second ne tri out cover
    (card_image_le.trans (by decide))
  have limit : powerCount 15 (ratio a (2, i)) (products t A) ≤ (edges L t 2 i).card := by
    rw [products, powerCount_row, ← card_filter]
    apply card_le_card
    intro x hx
    have eq := (mem_filter.mp hx).2
    rw [ratio_value ho.pos pair.1 L] at eq
    have different : L.site x ≠ L.site (x * t) := by
      intro same
      rw [same, ratio_diag L] at eq
      exact out eq.symm
    have edge := inj (mem_tripleEdges different) (mem_tripleEdges tri.symm) eq
    exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst edge, congrArg Prod.snd edge⟩
  omega

private theorem upper (ho : Odd k) (size : Fintype.card G = 11) (row : IsRow k A)
    (L : IndexedBlocks 15 A lengths a) {h : ℂ} (out : h ≠ 1) :
    ∑ t, powerCount 15 h (products t A) ≤ 44 := by
  let f (x y : G) : ℕ := if (A x * star (A y)) ^ 15 = h then 1 else 0
  let d (x y : G) : ℕ := if L.site y = L.site x then 1 else 0
  have point (x y) : f x y + f y x + d x y ≤ 1 := by
    have swap : (A x * star (A y)) ^ 15 = h → (A y * star (A x)) ^ 15 ≠ h := by
      intro l r
      have square : h ^ 2 = 1 := by
        rw [pow_two, ← l]
        conv_lhs => rhs; rw [l, ← r]
        rw [← mul_pow, star_eq_inv ho.pos.ne' (row x), star_eq_inv ho.pos.ne' (row y),
          ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_mul_div_cancel₀ (letter_ne_zero ho.pos.ne' (row y)),
          div_self (letter_ne_zero ho.pos.ne' (row x)), one_pow]
      have legal : h ∈ roots k := l ▸ letter_pow (letter_product_star (row x) (row y))
      exact out (coprime_roots (Nat.coprime_two_left.mpr ho) square legal)
    by_cases same : L.site y = L.site x
    · simp only [f, d, ratio_value ho.pos row L, same, ratio_diag L, ite_eq_right out.symm]
      decide
    simp only [f, d, ite_eq_right same]
    split <;> split <;> first | decide | exact (swap ‹_› ‹_›).elim
  have row_bound (x) : ∑ y, f x y + ∑ y, f y x ≤ 8 := by
    have le := sum_le_sum (s := univ) fun y _ => point x y
    have low : 3 ≤ ∑ y, d x y := by
      change 3 ≤ ∑ y, if L.site y = L.site x then 1 else 0
      rw [← card_filter]
      change 3 ≤ (sites L (L.site x)).card
      rw [sites_count size L]
      exact (by decide : ∀ i, 3 ≤ lengths i) _
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, size, smul_eq_mul] at le
    omega
  have total := sum_le_sum (s := univ) fun x _ => row_bound x
  rw [sum_add_distrib, sum_comm (f := fun x y => f y x), sum_const,
    card_univ, size, smul_eq_mul] at total
  simp only [products, powerCount_row]
  rw [sum_comm]
  have eq (x : G) : ∑ t, f x (x * t) = ∑ y, f x y := Equiv.sum_comp (Equiv.mulLeft x) (f x)
  change ∑ x, ∑ t, f x (x * t) ≤ _
  simp only [eq]
  omega

private theorem fixed_label (ho : Odd k) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (L : IndexedBlocks 15 A lengths a)
    (second : IsRow 15 B) (i : Fin 3) : a 2 ^ 15 = a i ^ 15 := by
  by_contra diff
  have out : ratio a (2, i) ≠ 1 := div_ne_one_of_ne diff
  have tri : i ≠ 2 := by rintro rfl; exact diff rfl
  have small := few_directions ho size pair L second
  have bound (t : G) :
      3 * (edges L t 2 i).card ≤ powerCount 15 (ratio a (2, i)) (products t A) := by
    by_cases ne : t = 1
    · have nil : edges L t 2 i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨left, right⟩ := (mem_filter.mp hx).2
        rw [ne, mul_one, left] at right
        exact tri right.symm
      simp [nil]
    exact edge_cost ho pair L second ne tri out (fun _ h => mem_tripleEdges h) small
  have sum := (sum_le_sum (s := univ) fun t _ => bound t).trans (upper ho size pair.1 L out)
  rw [← mul_sum, edge_total size L] at sum
  exact (by decide : ∀ j, 44 < 3 * (lengths 2 * lengths j)) i |>.not_ge sum

theorem fifteen_confined (ho : Odd k) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (first : Three k 3 3 5 (rowBag A))
    (second : IsRow 15 B) : Confined 15 A := by
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, shape⟩ := first
  have nz := letter_ne_zero ho.pos.ne' ha
  obtain ⟨L⟩ := triangle_blocks (by decide : Nat.Prime 3) (by decide) (by decide)
    (by decide : 3 ∣ 15) (by decide) (by decide) nz (letter_ne_zero ho.pos.ne' hb)
    (letter_ne_zero ho.pos.ne' hc) (full_block (by decide) nz) shape
  have labels := fixed_label ho size pair L second
  exact L.confined (fun i => (labels i).symm)

end ConductorDescent.SmallNorm.Time.Eleven
