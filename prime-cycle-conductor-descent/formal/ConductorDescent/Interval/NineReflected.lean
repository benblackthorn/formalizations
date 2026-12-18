module

import ConductorDescent.Interval.NineReflection
public import ConductorDescent.Interval.NineColumns
import ConductorDescent.Interval.NineFour

/-!
# A support obstruction for two pooled rectangles

Seven edges at a lag put four in one rectangle. Two of their
sources have the same quotient point. Exchanging the targets
gives opposite displacements inside that same bin.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {S T U V : Finset G}

omit [Fintype G] in
private theorem hit (π : G →* Three) (w : G → ℕ) (t : G)
    (low : ∀ x, cuts S T x ≤ w x) (many : 3 < cuts S T t) :
    ∃ x : G, π x = π t ∧ 0 < w x ∧ x ≠ t ∧ π (t * x⁻¹ * t) = π t ∧ 0 < w (t * x⁻¹ * t) := by
  have size : (univ : Finset Three).card < (S.filter fun a => a * t ∈ T).card := by
    rw [card_univ, Fintype.card_multiplicative, Fintype.card_fin]
    exact many
  obtain ⟨x, hx, y, hy, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (f := π) (fun _ _ => mem_univ _)
  have add {a b : G} (ha : a ∈ S) (hb : b * t ∈ T) (same : π a = π b) :
      π (a⁻¹ * (b * t)) = π t ∧ 0 < w (a⁻¹ * (b * t)) := by
    refine ⟨by rw [map_mul, map_inv, map_mul, same, inv_mul_cancel_left], ?_⟩
    exact lt_of_lt_of_le (card_pos.mpr
      ⟨a, mem_filter.mpr ⟨ha, by rwa [mul_inv_cancel_left]⟩⟩) (low _)
  have a := add (mem_filter.mp hx).1 (mem_filter.mp hy).2 eq
  have b := add (mem_filter.mp hy).1 (mem_filter.mp hx).2 eq.symm
  refine ⟨_, a.1, a.2, ?_, ?_⟩
  · intro h
    exact ne (mul_right_cancel (inv_mul_eq_iff_eq_mul.mp h).symm)
  simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using b

theorem no_twenty_eight (n : Fintype.card G = 27) (π : G →* Three)
    (h : Fin 3) (dv : ∀ x, 7 ∣ cuts S T x + cuts U V x)
    (cap : ∀ x, cuts S T x + cuts U V x < 14) :
    (read π S T h).1 + (read π U V h).1 ≠ 28 := by
  let w := fun x => cuts S T x + cuts U V x
  let E := univ.filter (fun t => π t = Multiplicative.ofAdd h)
  let D := E.filter fun t => 0 < w t
  have all : Reflects D := by
    intro t ht
    obtain ⟨mem, pos⟩ := mem_filter.mp ht
    have eq := (mem_filter.mp mem).2
    have many : 3 < cuts S T t ∨ 3 < cuts U V t := by
      have := Nat.le_of_dvd pos (dv t)
      unfold w at this
      omega
    have existsHit : ∃ x : G, π x = π t ∧ 0 < w x ∧ x ≠ t ∧
        π (t * x⁻¹ * t) = π t ∧ 0 < w (t * x⁻¹ * t) := by
      rcases many with l | r
      · exact hit π w t (fun x => Nat.le_add_right _ _) l
      exact hit π w t (fun x => Nat.le_add_left _ _) r
    obtain ⟨x, fx, px, ne, fy, py⟩ := existsHit
    exact ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fx.trans eq⟩, px⟩, ne,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fy.trans eq⟩, py⟩⟩
  have sum : ∑ t ∈ E, w t = D.card * 7 := by
    rw [← smul_eq_mul, ← sum_const]
    unfold D
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    have high : w t < 14 := cap _
    have dvd : 7 ∣ w t := dv _
    split <;> omega
  rw [← read_mass, ← read_mass, ← sum_add_distrib]
  change (∑ x ∈ E, w x) ≠ 28
  have := not_four n all
  omega

end ConductorDescent.Interval.Nine
