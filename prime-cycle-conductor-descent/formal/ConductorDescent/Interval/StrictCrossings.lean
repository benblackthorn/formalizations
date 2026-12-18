module

public import ConductorDescent.Interval.StrictDouble
public import ConductorDescent.Interval.TimeCuts
import ConductorDescent.Interval.TimeBlocks

/-!
# Crossing capacity for two different lengths

At each nonidentity lag the number of crossings in a fixed
direction cannot exceed the number of cycles. A negative row
can lose one site from just one block. Removing from the
smaller block gives the weaker lower bound.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r c : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}

theorem Double.blocks (h : Double k q r A) (hk : k ≠ 0) :
    ∃ S T : Finset G, Disjoint S T ∧ Block A q S ∧ Block A r T ∧
      q ≤ S.card + 1 ∧ r ≤ T.card + 1 ∧ q + r ≤ S.card + T.card + 1 ∧
      (q + r + 1 = Fintype.card G → S.card = q ∧ T.card = r) := by
  rcases h.total with neg | pos
  · obtain ⟨_, _, a, ha, b, hb, eq⟩ := (h.minus neg).2
    obtain ⟨S, T, dis, size, l, u, left, right⟩ :=
      completed_blocks hk h.left h.right ha hb eq
    exact ⟨S, T, dis, left, right, l, u, by omega, by omega⟩
  obtain ⟨a, ha, b, hb, eq⟩ := h.plus pos
  obtain ⟨S, T, dis, l, u, left, right⟩ := full_blocks hk h.left h.right ha hb
    (show cycleBag q a + cycleBag r b ≤ rowBag A by rw [eq]; exact le_add_self)
  exact ⟨S, T, dis, left, right, by omega, by omega, by omega, fun _ => ⟨l, u⟩⟩

variable [Group G]

theorem Double.bound (h : Double k q r A) (hk : k ≠ 0) (row : IsRow k A) (diff : q ≠ r)
    (cap : ∀ t : G, t ≠ 1 →
      ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.length ≤ c) :
    (q - 1) * r ≤ (Fintype.card G - 1) * c ∧
      (q + r + 1 = Fintype.card G → q * r ≤ (Fintype.card G - 1) * c) := by
  obtain ⟨S, T, dis, left, right, l, u, tot, pos⟩ := h.blocks hk
  have upper : S.card * T.card ≤ (Fintype.card G - 1) * c := by
    apply capacity dis
    intro t ne
    obtain ⟨L, pack, small⟩ := cap t ne
    exact (pack.cross hk row h.left h.right diff left right).trans small
  constructor
  · refine le_trans ?_ upper
    rcases le_or_gt r T.card with ok | small
    · exact Nat.mul_le_mul (by omega) ok
    have := h.sorted
    have := h.left.two_le
    apply le_trans (b := q * (r - 1))
    · rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
      omega
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro eq
    rwa [← (pos eq).1, ← (pos eq).2]

end ConductorDescent.Interval.Strict
