module

public import ConductorDescent.Interval.Upper.PositiveBounds
public import ConductorDescent.Interval.Upper.EvenSigns
import ConductorDescent.Interval.ShortRows

/-!
# The four-cycle interval outside the small triple cases

After the even lengths and the wide rectangles, a least prime
of eleven or thirteen and an odd completed length of at least
three times that prime are the only cases left.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

/-- A single prime length accounts for every block of the signed row. -/
@[expose]
def SameLength (k : ℕ) (A : G → ℂ) : Prop :=
  ∃ r, Nat.Prime r ∧ r ∣ k ∧ (Minus k r A ∨ Plus k r A)

theorem Regular.single (first : Regular k A) (b : Bounds k p G) (row : IsRow k A)
    (sa : rowSum A = -1 ∨ rowSum A = 1) : SameLength k A := by
  rcases sa with sa | sa
  · obtain ⟨r, rp, rd, h⟩ := regular_negative b row sa first
    exact ⟨r, rp, rd, .inl h⟩
  obtain ⟨r, rp, rd, h⟩ := regular_positive b row sa first
  exact ⟨r, rp, rd, .inr h⟩

variable [Group G]

theorem same_signs (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (odd : Odd (Fintype.card G + 1)) (first : SameLength k A) (second : SameLength k B)
    (forbid : ∀ r, Nat.Prime r → r ∣ k → Plus k r A → Plus k r B →
      Fintype.card G = 3 * r + 1 → r < 17 → False) : Agreed k A B := by
  obtain ⟨r, rp, rd, l⟩ := first
  obtain ⟨q, qp, qd, m⟩ := second
  rcases l with l | l <;> rcases m with m | m
  · exact agree b rp rd l qp qd m
  · exact (odd_mixed b pair odd rp rd l qp qd m).elim
  · exact (odd_mixed b (swap_pair pair) odd qp qd m rp rd l).elim
  have eq := agree_positive b rp rd l qp qd m
  subst q
  obtain ⟨len, high⟩ := positive_bounds b pair odd rp rd l m
  exact (forbid r rp rd l m len high).elim

theorem regular_signs (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (odd : Odd (Fintype.card G + 1)) (first : Regular k A) (second : Regular k B)
    (forbid : ∀ r, Nat.Prime r → r ∣ k → Plus k r A → Plus k r B →
      Fintype.card G = 3 * r + 1 → r < 17 → False)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    Agreed k A B :=
  same_signs b pair odd (first.single b pair.1 sa) (second.single b pair.2.1 sb) forbid

theorem wide_signs (b : Bounds k p G)
    (odd : Odd (Fintype.card G + 1)) (wide : 17 ≤ p ∨ Fintype.card G + 1 < 3 * p) :
    Signed k G := by
  intro A B pair sa sb
  refine regular_signs b pair odd (wide_regular b pair odd wide)
    (wide_regular b (swap_pair pair) odd wide) ?_ sa sb
  intro r rp rd _ _ len high
  have := b.low rp rd
  omega

end ConductorDescent.Interval.Upper
