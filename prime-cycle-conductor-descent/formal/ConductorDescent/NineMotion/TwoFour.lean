module

public import ConductorDescent.NineMotion.Comparison
public import ConductorDescent.NineMotion.Capacity.Normalize

/-!
# The remaining unequal products

When two products use at most six pentagons and their sum
vanishes modulo five, the two singles must occur together.
-/

public section

namespace ConductorDescent.NineMotion

/-- A pair of singles opposite a pair of doubles. -/
@[expose]
def TwoFour : Prop :=
  ∃ S T U V : Finset (ZMod 29), ProductSize S T 1 1 ∧ ProductSize U V 2 2 ∧
    ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d

theorem short_iff : ShortComparison ↔ TwoFour := by
  constructor
  · rintro ⟨S, T, U, V, p, q, r, s, hx, hy, hs, _, h⟩
    rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hp, hr⟩
    · exact ⟨S, T, U, V, hx, hy, h⟩
    · exact ⟨U, V, S, T, hy, hx, fun d => by rw [add_comm]; exact h d⟩
    exact (Capacity.no_three_three hx hy hp hr h).elim
  rintro ⟨S, T, U, V, hx, hy, h⟩
  exact ⟨S, T, U, V, 1, 1, 2, 2, hx, hy, .inl ⟨rfl, rfl, rfl, rfl⟩, joint_support h, h⟩

theorem fixed_of_two_four (hs : ¬TwoFour) (hi : ¬InteriorComparison) : StableFrom 2 :=
  fixed_of_comparisons (mt short_iff.mp hs) hi

end ConductorDescent.NineMotion
