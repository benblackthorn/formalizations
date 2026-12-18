module

public import ConductorDescent.Interval.NineteenSites

/-!
# Counting products within the long block

The overlap of two translates bounds the internal count. For
a sharper bound, distinguish the crossings to the short block
from the possible crossing to the singleton.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

theorem powered {a b : ℂ} (d : q ∣ m) (eq : a ^ q = b ^ q) : a ^ m = b ^ m := by
  obtain ⟨r,rfl⟩ := d
  rw [pow_mul, pow_mul, eq]

omit [Fintype G] in
theorem product_eq (hk : k ≠ 0) (row : IsRow k A) (x t : G) (m : ℕ) :
    (A x * star (A (x * t))) ^ m = A x ^ m / A (x * t) ^ m := by
  rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow]

theorem product_sites (A : G → ℂ) (t : G) (m : ℕ) (z : ℂ) :
    powerCount m z (products t A) =
      (univ.filter fun x => (A x * star (A (x * t))) ^ m = z).card := by
  rw [products, powerCount_row, card_filter]

omit [Fintype G] in
theorem cut_cap (S T : Finset G) (t : G) : cuts S T t ≤ T.card := by
  apply card_le_card_of_injOn (fun x => x * t)
  · exact fun _ h => (mem_filter.mp h).2
  exact fun _ _ _ _ h => mul_right_cancel h

namespace Division

variable (P : Division k q s A)

theorem remaining (t : G) :
    P.T.card ≤ cuts P.T P.T t + cuts P.T P.S t + P.U.card := by
  have eq : P.T.card = cuts P.T P.T t + cuts P.T P.S t + cuts P.T P.U t := by
    simp only [cuts, card_filter, ← sum_add_distrib]
    conv_lhs => rw [← mul_one P.T.card, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x _
    have no : x * t ∈ P.S → x * t ∉ P.T := fun h => disjoint_left.mp P.dis h
    simp only [U, mem_compl, mem_union]
    split_ifs <;> simp_all
  exact eq.trans_le (Nat.add_le_add_left (cut_cap P.T P.U t) _)

theorem internal (d : s ∣ m) (t : G) :
    cuts P.T P.T t ≤ powerCount m 1 (products t A) := by
  rw [product_sites]
  apply card_le_card
  intro x hx
  obtain ⟨l,u⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  exact ⟨mem_univ _, by rw [product_eq P.hk P.row, powered d (P.long.2 _ l _ u),
    div_self (pow_ne_zero _ (letter_ne_zero P.hk (P.row _)))]⟩

theorem many (d : s ∣ m) (t : G) :
    2 * P.T.card ≤ 19 + powerCount m 1 (products t A) := by
  let U := P.T.filter fun x => x * t ∉ P.T
  have bound : U.card ≤ P.Tᶜ.card := by
    simpa only [cuts, U, mem_compl] using cut_cap P.T P.Tᶜ t
  have top := card_le_univ P.T
  rw [P.size] at top
  have total : cuts P.T P.T t + U.card = P.T.card :=
    card_filter_add_card_filter_not _
  rw [card_compl, P.size] at bound
  have := P.internal d t
  omega

theorem required (d : s ∣ m) (t : G) :
    (s = 13 → 14 ≤ powerCount m 1 (products t A) + cuts P.T P.S t + 2) ∧
    (s = 11 → 12 ≤ powerCount m 1 (products t A) + cuts P.T P.S t + 2) := by
  have := P.sites
  have := P.remaining t
  have := P.internal d t
  omega

end Division

end ConductorDescent.Interval.Nineteen
