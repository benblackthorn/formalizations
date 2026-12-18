module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.SmallNorm.LagAxes

/-!
# The three possible agreement counts at seventeen

A triple of product one containing one has an inverse pair left over.
There can be zero, one or three copies of one. On the two projections
of a corrected list, the two corrections force the first triple to
contain one whenever the second triple has at most one copy.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k : ℕ} {U : Multiset ℂ}

private theorem triple (card : U.card = 3) (unit : U.prod = 1) (pos : 0 < U.count 1) :
    ∃ x : ℂ, U = 1 ::ₘ x ::ₘ {x⁻¹} := by
  obtain ⟨V, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp pos)
  rw [Multiset.card_cons] at card
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp (show V.card = 2 by omega)
  change (1 ::ₘ x ::ₘ ({y} : Multiset ℂ)).prod = 1 at unit
  rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_singleton, one_mul] at unit
  have nx : x ≠ 0 := fun h => zero_ne_one ((zero_mul y).symm.trans (h ▸ unit))
  refine ⟨x, ?_⟩
  rw [(mul_eq_one_iff_eq_inv₀ nx).mp ((mul_comm y x).trans unit)]
  rfl

theorem triple_reverse (card : U.card = 3) (unit : U.prod = 1)
    (pos : 0 < U.count 1) (z : ℂ) : U.count z = U.count z⁻¹ := by
  obtain ⟨x, rfl⟩ := triple card unit pos
  simp only [Multiset.count_cons, Multiset.count_singleton, inv_one, inv_eq_iff_eq_inv,
    inv_inv]
  omega

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {t : G}

/-- The corrected number of seventh-power agreements. -/
@[expose]
noncomputable def score (A B : G → ℂ) (t : G) : ℕ :=
  powerCount 7 1 (rowBag (correctedList A B t))

theorem score_choices (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (rows : SeventeenRows k A B) (ne : t ≠ 1) :
    score A B t = 3 ∨ score A B t = 10 ∨ score A B t = 24 := by
  obtain ⟨_, _, counts, s, w, _, unit, _⟩ := seventeen_axes hk size hA hB rows ne
  rw [score, counts.seven _ (one_pow _), s]
  have := triple_ones w unit
  omega

theorem score_low (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (rows : SeventeenRows k A B) (ne : t ≠ 1)
    (low : score A B t < 24) {z : ℂ} (hz : z ∈ roots 7) :
    powerCount 5 z (rowBag (correctedList A B t)) =
      powerCount 5 z⁻¹ (rowBag (correctedList A B t)) := by
  obtain ⟨U, V, counts, s, w, left, right, two⟩ := seventeen_axes hk size hA hB rows ne
  rw [score, counts.seven _ (one_pow _), s] at low
  have := triple_ones w right
  have inv : z⁻¹ ∈ roots 7 := by
    change z⁻¹ ^ 7 = 1
    rw [inv_pow, show z ^ 7 = 1 from hz, inv_one]
  rw [counts.five z hz, counts.five _ inv, triple_reverse s left (by omega)]

theorem score_high (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (rows : SeventeenRows k A B) (ne : t ≠ 1)
    (high : 24 ≤ score A B t) {z : ℂ} (hz : z ∈ roots 5) (diff : z ≠ 1) :
    powerCount 7 z (rowBag (correctedList A B t)) = 3 := by
  obtain ⟨U, V, counts, s, w, _, unit, _⟩ := seventeen_axes hk size hA hB rows ne
  rw [score, counts.seven _ (one_pow _), s] at high
  have := triple_ones w unit
  have full : V.count 1 = V.card := by omega
  have zero : V.count z = 0 := Multiset.count_eq_zero.mpr fun h =>
    diff (Multiset.count_eq_card.mp full z h).symm
  rw [counts.seven z hz, s, zero]

end ConductorDescent.SmallNorm
