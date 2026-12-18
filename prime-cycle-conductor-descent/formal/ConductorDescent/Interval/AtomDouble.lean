module

public import ConductorDescent.Interval.AtomDavenport
import ConductorDescent.Interval.AtomDrop

/-!
# Two full incidences at order 43

The transferred shift moves at most ten points in all. A bin divisible
by eleven would have to be invariant, contrary to its total mass.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {G : Type u} [CommGroup G] [Fintype G] {A B C D : Finset G}

omit [Fintype G] in
private theorem positive {t : G} (mem : t ∈ A⁻¹ * B) : 0 < cuts A B t := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp mem
  obtain ⟨w, hw, rfl⟩ := mem_inv.mp hx
  exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, by simpa using hy⟩⟩

theorem no_double (n : Fintype.card G = 43) (a : A.card = 11) (b : B.card = 11)
    (c : C.card = 11) (e : D.card = 11)
    (dv : ∀ t, 11 ∣ cuts A B t + cuts C D t) : False := by
  let U := A⁻¹ * B ∪ C⁻¹ * D
  have point (t : G) (ht : t ∈ U) : 11 ≤ cuts A B t + cuts C D t := by
    apply Nat.le_of_dvd _ (dv t)
    rcases mem_union.mp ht with l | r
    · exact Nat.add_pos_left (positive l) _
    exact Nat.add_pos_right _ (positive r)
  have total := (sum_le_sum point).trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_const, smul_eq_mul, sum_add_distrib, cuts_sum, cuts_sum, a, b, c, e] at total
  have u : U.card ≤ 22 := by omega
  have l : A⁻¹ * B ⊆ U := subset_union_left
  obtain ⟨d, ne, small⟩ := low_cross n ((card_inv _).trans a) b ((card_le_card l).trans u)
  have other := transfer n ((card_inv _).trans a) b ((card_inv _).trans c) e small u l
    subset_union_right
  let f (t : G) := cuts A B t + cuts C D t
  have always (t : G) : f (t * d) = f t := by
    have fw := Nat.add_le_add (drop A B t d) (drop C D t d)
    have bw := Nat.add_le_add (drop A B (t * d) d⁻¹) (drop C D (t * d) d⁻¹)
    rw [mul_inv_cancel_right, inverse_cross, inverse_cross] at bw
    have := dv t
    have := dv (t * d)
    unfold f
    omega
  apply ne (period_one f _ always)
  unfold f
  rw [sum_add_distrib, cuts_sum, cuts_sum, a, b, c, e, n]
  decide

end ConductorDescent.Interval.Atom
