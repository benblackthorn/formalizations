module

public import ConductorDescent.Interval.NineGrades

/-!
# Divisibility of the colour columns

Away from the identity the overlap equation gives
42 for grade difference one and 78 for grade difference
zero. After correction each of the seven colour columns
therefore has size six or twelve.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset Digits
open scoped Classical

variable {H : Type v} [CommGroup H] [Fintype H]

/-- Off the identity, all the required colour columns vanish modulo three. -/
@[expose]
def Divisible (A B : H → Fin 49 → ℕ) : Prop :=
  ∀ t : H, t ≠ 1 → ∀ d : Fin 7, d = 0 ∨ d = 1 → ∀ c : Fin 7,
    3 ∣ mass A t (join d c) + mass B t (join d c)

private theorem divisible {A B : H → Fin 49 → ℕ} {D E : H → Fin 7 → ℕ}
    {m : H → Fin 7 → ℕ} (a : Binary A D) (b : Binary B E)
    (p : Projected 3 A B (fun y j => m y (grade j)))
    (q : Projected 3 D E (fun y j => m y j * 7))
    (sum : ∀ t : H, t ≠ 1 → dot (fun y => D y 1) t + dot (fun y => E y 1) t = 42) :
    Divisible A B := by
  intro t ne d hd c
  have eq := sum t ne
  obtain ⟨a1,a0⟩ := a.columns t
  obtain ⟨b1,b0⟩ := b.columns t
  have low := q t d
  have full := p t (join d c)
  simp only [grade_join,ne,false_and,↓reduceIte,add_zero] at low full
  rcases hd with rfl | rfl <;> split_ifs at low full <;> omega

variable {G : Type u} [Group G] [Fintype G] {π : G →* H}
  {a b : G → Fin 49} {ε : Bool}

theorem conditions (h : Oriented a b Prism.equal ε) (n : Fintype.card G = 27)
    (nine : Fintype.card H = 9) (onto : Function.Surjective π) :
    Binary (Digits.table π a) (Digits.table π (grade ∘ a)) ∧
    Binary (Digits.table (view π ε) b) (Digits.table (view π ε) (grade ∘ b)) ∧
    Divisible (Digits.table π a) (Digits.table (view π ε) b) := by
  obtain ⟨m,p,q⟩ := h.project n onto
  have l := h.left.frame n onto
  have r := h.right.frame n (view_onto onto ε)
  rw [three_above n nine onto] at l p q
  rw [three_above n nine (view_onto onto ε)] at r
  exact ⟨l,r,divisible l r p q fun _ ne => overlap h n nine onto ne⟩

end ConductorDescent.Interval.Nine
