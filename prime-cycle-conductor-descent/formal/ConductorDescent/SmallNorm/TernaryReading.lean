module

public import ConductorDescent.SmallNorm.TernaryClock

/-!
# Reading in pairs of reflected sites

After the two anchors, read sites at distances one, two and so on
from the nearer anchor. The reflection interchanging the anchors
then acts by adjacent transpositions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Fin.CommRing

universe u

variable {G : Type u} [Group G] {e : Fin 11 ≃ G}

/-- Time at each reading position, starting with the anchors zero and one. -/
@[expose]
def reading : Equiv.Perm (Fin 11) where
  toFun := ![0, 1, 2, 10, 3, 9, 4, 8, 5, 7, 6]
  invFun := ![0, 1, 2, 4, 6, 8, 10, 9, 7, 5, 3]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- Permutation of reading positions induced by the time reflection about the anchors. -/
@[expose]
def reflect : Equiv.Perm (Fin 11) where
  toFun := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 10]
  invFun := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 10]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem reflected (i : Fin 11) : reading (reflect i) = 1 - reading i := by
  have t : ∀ j, reading (reflect j) = 1 - reading j := by decide
  exact t i

theorem Clock.reverse (c : Clock e) : Clock ((Equiv.neg _).trans e) := by
  refine ⟨by simpa using c.zero, ?_⟩
  intro i j
  simp only [Equiv.trans_apply, Equiv.neg_apply, neg_add, c.add]

theorem Clock.read_reverse (c : Clock e) (x : G) (A : G → ℂ) (i : Fin 11) :
    fromSite ((Equiv.neg _).trans e) (x * e 1) A (reading i) =
      fromSite e x A (reading (reflect i)) := by
  simp only [fromSite, Equiv.trans_apply, Equiv.neg_apply, reflected, sub_eq_add_neg, c.add,
    mul_assoc]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
