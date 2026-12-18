module

public import ConductorDescent.Interval.Upper.Population
public import ConductorDescent.SmallNorm.RatioTotals

/-!
# Counting pairs at a prescribed nonidentity ratio
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

variable {m : ℕ} {D S T : Finset ℂ}

private theorem shifted (nz : z ≠ 0) (q : ℕ) (a : ℂ) (X : Multiset ℂ) :
    (X.map fun x => if x ^ q / z = a then 1 else 0).sum = powerCount q (a * z) X := by
  induction X using Multiset.induction_on with
  | empty => simp [powerCount]
  | cons x X ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    rw [powerCount, powerCount, Multiset.map_cons, Multiset.count_cons, add_comm]
    exact congrArg (_ + ·) (if_congr ((div_eq_iff nz).trans eq_comm) rfl rfl)

theorem shifted_counts (nz : z ≠ 0) (q : ℕ) (X Y : Multiset ℂ) :
    (X.map fun x => Y.count (x ^ q / z)).sum =
      (Y.map fun a => powerCount q (a * z) X).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    simp only [Multiset.count_cons, Multiset.sum_map_add, Multiset.map_cons, Multiset.sum_cons,
      shifted nz, ih]
    exact add_comm _ _

theorem adjust_links (nz : z ≠ 0) (ne : z ≠ 1) (q : ℕ) (X : Multiset ℂ) :
    links q z ({1} + X) ({1} + X) =
      links q z X X + powerCount q z X + powerCount q z⁻¹ X := by
  have singleton (v : ℂ) (Y : Multiset ℂ) :
      links q v {1} Y = powerCount q v⁻¹ Y := by
    simp [links]
  have self : links q z {1} {1} = 0 := by
    rw [singleton, powerCount, Multiset.map_singleton, one_pow, Multiset.count_singleton]
    exact ite_eq_right (by simpa using ne)
  rw [links_left, links_right, links_right, self, zero_add, singleton, links_reverse nz q X {1},
    singleton, inv_inv]
  ac_rfl

theorem remove_links (nz : z ≠ 0) (ne : z ≠ 1) (q : ℕ) (X : Multiset ℂ) :
    links q z ({1} + X) ({1} + X) = links q z X X +
      powerCount q z ({1} + X) + powerCount q z⁻¹ ({1} + X) := by
  have zero (a : ℂ) (na : a ≠ 1) : powerCount q a {1} = 0 := by
    rw [powerCount, Multiset.map_singleton, one_pow, Multiset.count_singleton, ite_eq_right na]
  rw [adjust_links nz ne, powerCount_add, powerCount_add, zero z ne,
    zero z⁻¹ (by simpa using ne), zero_add, zero_add]

end ConductorDescent.Interval.Upper
