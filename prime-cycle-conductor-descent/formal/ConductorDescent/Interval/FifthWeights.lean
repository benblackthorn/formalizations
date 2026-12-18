module

public import ConductorDescent.Interval.FifthPairs

/-!
# Weight and singleton bounds for the whole lag

Keep a specified outside cycle, then count all remaining cycles
and their minimum charges.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

theorem Tile.weights (first : Tile k A B t r z) (L : Layout k A) (R : Layout k B)
    (n : Fintype.card G = 16) (d e : ℕ)
    (step : ∀ q w, Tile k A B t q w →
      q = 5 ∨ (q = 7 ∧ d ≤ cost L R t (cycleBag q w)) ∨
        (q = r ∧ e ≤ cost L R t (cycleBag q w)))
    (init : e ≤ cost L R t (cycleBag r z)) :
    ∃ a b c : ℕ, 34 = 5*a + 7*b + r*c ∧ 0 < c ∧ d*b + e*c ≤ 4 := by
  have go (X : Multiset ℂ) (h : Cycles k X) (Y : Multiset ℂ) (part : Cycles k Y)
      (eq : rowBag (correctedList A B t) = X + Y) :
      ∃ a b c : ℕ, X.card = 5*a + 7*b + r*c ∧ d*b + e*c ≤ cost L R t X := by
    induction h generalizing Y with
    | nil => exact ⟨0,0,0,by simp⟩
    | @cons q w qp qd hw V cy ih =>
      have tile : Tile k A B t q w := ⟨qp,qd,hw,_,cy.add part,by rw [eq,add_assoc]⟩
      obtain ⟨a,b,c,s,u⟩ := ih _ (.cons q w qp qd hw part) (by rw [eq,add_assoc,add_left_comm])
      rw [Multiset.card_add,card_cycleBag,cost_add,s]
      rcases step q w tile with rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact ⟨a+1,b,c,by omega⟩
      · refine ⟨a,b+1,c,?_⟩
        rw [Nat.mul_succ d]
        omega
      refine ⟨a,b,c+1,?_⟩
      rw [Nat.mul_succ,Nat.mul_succ]
      omega
  obtain ⟨X,h,eq⟩ := first.tail
  have lead : Cycles k (cycleBag r z) := by
    simpa only [add_zero] using Cycles.cons r z first.prime first.divides first.letter .nil
  obtain ⟨a,b,c,s,u⟩ := go X h _ lead (by rw [eq,add_comm])
  have len : (rowBag (correctedList A B t)).card = 34 := by rw [corrected_length,n]
  have charge := allowance L R t
  rw [eq,Multiset.card_add,card_cycleBag] at len
  rw [eq,cost_add] at charge
  have := L.shape.one
  have := R.shape.one
  refine ⟨a,b,c+1,?_⟩
  rw [Nat.mul_succ,Nat.mul_succ]
  omega

theorem Tile.options (first : Tile k A B t r z) (other : Tile k A B t q w)
    (hk : 0 < k) (least : 5 = k.minFac) (l : L.Pentagons) (u : R.Pentagons)
    (big : 11 ≤ r) : q = 5 ∨ (q = 7 ∧ r = 11) ∨ q = r := by
  by_cases eq : r = q
  · exact .inr (.inr eq.symm)
  have := other.high least
  by_cases hi : 7 ≤ q
  · have := first.pair_bound other hk l u (by omega) hi eq
    omega
  omega

end ConductorDescent.Interval.SignedEven
