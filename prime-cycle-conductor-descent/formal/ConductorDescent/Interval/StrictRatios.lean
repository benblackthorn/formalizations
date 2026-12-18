module

public import ConductorDescent.Interval.StrictCoverage
import ConductorDescent.SmallNorm.Labels

/-!
# Ratio coverage at each lag

Each exceptional site affects at most two products. The other
products have labels in the base class or among the ratios of
distinct retained labels. This applies without any commutativity
assumption on the time group.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k m a b e f : ℕ} {G : Type u} [Group G] [Fintype G]
    {A B : G → ℂ} {D E : Finset ℂ}

omit [Group G] in
private theorem mass_row (m : ℕ) (D : Finset ℂ) (A : G → ℂ) :
    mass m D (rowBag A) = ∑ x, if A x ^ m ∈ D then 1 else 0 := by
  simp only [mass, powerCount_row]
  rw [sum_comm]
  simp only [sum_ite_eq]

private theorem products_cover (hk : k ≠ 0) (row : IsRow k A) (t : G)
    (one : (1 : ℂ) ∈ E) (sub : ratios D ⊆ E)
    (full : (rowBag A).card ≤ mass m D (rowBag A) + e) :
    Fintype.card G ≤ mass m E (products t A) + 2 * e := by
  let s := fun x => if A x ^ m ∈ D then 1 else 0
  let p := fun x => if (A x * star (A (x * t))) ^ m ∈ E then 1 else 0
  have point (x : G) : s x + s (x * t) ≤ 1 + p x := by
    unfold s p
    split
    · rename_i hx
      split
      · rename_i hy
        have hit : (A x * star (A (x * t))) ^ m ∈ E := by
          rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow]
          by_cases eq : A x ^ m = A (x * t) ^ m
          · rwa [eq, div_self (pow_ne_zero m (letter_ne_zero hk (row _)))]
          exact sub (mem_image.mpr ⟨(_, _), mem_offDiag.mpr ⟨hx, hy, eq⟩, rfl⟩)
        rw [ite_eq_left hit]
      omega
    split <;> omega
  have bound := sum_le_sum (s := univ) (fun x _ => point x)
  have again : (∑ x, s (x * t)) = ∑ x, s x := Equiv.sum_comp (Equiv.mulRight t) s
  rw [sum_add_distrib, sum_add_distrib, again, sum_const, card_univ, smul_eq_mul,
    mul_one] at bound
  rw [card_rowBag, mass_row] at full
  rw [products, mass_row]
  unfold s p at bound
  omega

theorem Cover.fixed (l : Cover m a e (rowBag A)) (r : Cover m b f (rowBag B))
    (hk : k ≠ 0) (left : IsRow k A) (right : IsRow k B) :
    ∃ D : Finset ℂ, D.card ≤ a * (a - 1) + b * (b - 1) + 1 ∧
      ∀ t : G, (rowBag (correctedList A B t)).card ≤
        mass m D (rowBag (correctedList A B t)) + (2 * e + 2 * f) := by
  obtain ⟨D, d, u⟩ := l
  obtain ⟨F, g, v⟩ := r
  let E := insert (1 : ℂ) (ratios D ∪ ratios F)
  have one : (1 : ℂ) ∈ E := mem_insert_self _ _
  refine ⟨E, (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
    (Nat.add_le_add (SmallNorm.ratios_bound d) (SmallNorm.ratios_bound g)))), ?_⟩
  intro t
  have x := products_cover hk left t one
    (subset_union_left.trans (subset_insert _ _)) u
  have y := products_cover hk right t one
    (subset_union_right.trans (subset_insert _ _)) v
  have eq : mass m E (rowBag (correctedList A B t)) =
      2 + mass m E (products t A) + mass m E (products t B) := by
    simp only [mass, corrected_power, sum_add_distrib, sum_ite_eq, one, ↓reduceIte]
  rw [corrected_length, eq]
  omega

theorem Cover.corrected (l : Cover m a e (rowBag A)) (r : Cover m b f (rowBag B))
    (hk : k ≠ 0) (left : IsRow k A) (right : IsRow k B) (t : G) :
    Cover m (a * (a - 1) + b * (b - 1) + 1) (2 * e + 2 * f)
      (rowBag (correctedList A B t)) := by
  obtain ⟨D, few, all⟩ := l.fixed r hk left right
  exact ⟨D, few, all t⟩

theorem Cover.force (h : Cover m a e (rowBag A)) (hk : k ≠ 0) (row : IsRow k A)
    {t : G} {L : List ℕ} (pack : Packing k (rowBag (correctedList A B t)) L)
    (lo : 2 * e + (a * (a - 1) + 1) * L.length < Fintype.card G) : ∃ q ∈ L, q ∣ m := by
  by_contra! free
  obtain ⟨D, d, full⟩ := h
  let E := insert (1 : ℂ) (ratios D)
  have size : E.card ≤ a * (a - 1) + 1 := (card_insert_le _ _).trans
    (Nat.succ_le_succ (SmallNorm.ratios_bound d))
  have low := products_cover hk row t (mem_insert_self _ _) (subset_insert _ _) full
  have high : mass m E (products t A) ≤ E.card * L.length := by
    rw [mass, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun z _ => pack.products_le hk free z
  change Fintype.card G ≤ mass m E _ + _ at low
  exact lo.not_ge (by have := Nat.mul_le_mul_right L.length size; omega)

end ConductorDescent.Interval.Strict
