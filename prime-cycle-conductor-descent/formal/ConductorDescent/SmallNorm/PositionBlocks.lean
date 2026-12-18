module

public import ConductorDescent.SmallNorm.PentagonTest

/-!
# Factoring the time moment by position blocks

Pull a partition of the row bag back to the sites. A test of
the moment is the product over the blocks of a forward and a
reverse translation quotient. All multiplicities stay attached
to the original sites.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {G : Type u} {B : G → ℂ} {X Y : Multiset G}
  {D E U V : Multiset ℂ} {w v : ℂ}

private theorem split_sites (eq : X.map B = D + E) :
    ∃ L R : Multiset G, X = L + R ∧ L.map B = D ∧ R.map B = E := by
  classical
  induction D using Multiset.induction_on generalizing X with
  | empty => exact ⟨0, X, (zero_add _).symm, Multiset.map_zero _, by simpa using eq⟩
  | cons z D ih =>
    rw [Multiset.cons_add] at eq
    obtain ⟨x, hx, rfl, rest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr eq
    obtain ⟨L, R, h, l, r⟩ := ih rest
    refine ⟨x ::ₘ L, R, ?_, by rw [Multiset.map_cons, l], r⟩
    rw [Multiset.cons_add, ← h, Multiset.cons_erase hx]

theorem four_blocks [Fintype G] (eq : rowBag B = D + (E + (U + V))) :
    ∃ L X Y Z : Multiset G, univ.val = L + (X + (Y + Z)) ∧
      L.map B = D ∧ X.map B = E ∧ Y.map B = U ∧ Z.map B = V := by
  obtain ⟨L, M, h, l, m⟩ := split_sites eq
  obtain ⟨X, N, x, a, n⟩ := split_sites m
  obtain ⟨Y, Z, y, b, c⟩ := split_sites n
  exact ⟨L, X, Y, Z, by rw [h, x, y], l, a, b, c⟩

variable [CommGroup G]

/-- Product of the sites in one block, weighted by the target membership. -/
@[expose]
noncomputable def weighted (B : G → ℂ) (D : Multiset ℂ) (X : Multiset G) (z : ℂ) : G :=
  (X.map fun i => i ^ D.count (z * B i)).prod

/-- Ratio for a change of the fifth-root coordinate. -/
@[expose]
noncomputable def strip (B : G → ℂ) (D : Multiset ℂ) (X : Multiset G) (w v d : ℂ) : G :=
  weighted B D X (d / w) / weighted B D X (d / v)

/-- Forward and reverse ratios in a position block. -/
@[expose]
noncomputable def profile (B : G → ℂ) (D : Multiset ℂ) (X : Multiset G) (w v d : ℂ) : G :=
  strip B D X w v d * strip B D X v⁻¹ w⁻¹ d⁻¹

theorem weighted_empty {z : ℂ} (out : ∀ i ∈ X, z * B i ∉ D) : weighted B D X z = 1 := by
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
  rw [Multiset.count_eq_zero.mpr (out i hi), pow_zero]

private theorem profile_add (B : G → ℂ) (D : Multiset ℂ) (X Y : Multiset G) (w v d : ℂ) :
    profile B D (X + Y) w v d = profile B D X w v d * profile B D Y w v d := by
  simp only [profile, strip, weighted, Multiset.map_add, Multiset.prod_add, ← div_mul_div_comm]
  exact mul_mul_mul_comm _ _ _ _

private theorem profile_all [Fintype G] (nw : w ≠ 0) (v d : ℂ) :
    profile B D univ.val w v d = difference (w / v) (moment B D) (d / w) := by
  have eq (z) : weighted B D univ.val z = targets B D z := rfl
  rw [difference_apply, div_mul_div_cancel₀ nw, moment, moment, profile, strip, strip,
    eq, eq, eq, eq, inv_div, inv_div, inv_div_inv, inv_div_inv]
  rw [div_div_div_comm, div_eq_mul_inv _ (_ / _), inv_div]

theorem block_relation [Fintype G] (law : RectangleLaw (moment B D))
    (nw : w ≠ 0) (hv : w / v ∈ roots 5) {L Z : Multiset G}
    (eq : univ.val = L + (X + (Y + Z)))
    (empty : ∀ d ∈ roots 7, profile B D L w v d = 1) :
    ∃ c, ∀ d ∈ roots 7,
      profile B D X w v d * profile B D Y w v d * profile B D Z w v d = c := by
  refine ⟨difference (w / v) (moment B D) (1 / w), fun d hd => ?_⟩
  have h := law _ hv d hd 1 (one_pow _) w nw
  rw [← profile_all nw, eq, profile_add, profile_add, profile_add, empty d hd, one_mul,
    ← mul_assoc] at h
  exact h

end ConductorDescent.SmallNorm
