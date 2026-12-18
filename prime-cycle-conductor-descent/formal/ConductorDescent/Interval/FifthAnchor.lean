module

public import ConductorDescent.Interval.FifthSingleton

/-!
# One positive row lies in the thirty-fifth roots

With a common nonidentity label on the first triangle, each
singleton ratio needs seventy-five occurrences. The opposite
triangle must have two vertices at one and can give at most
fifty-five of those occurrences.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

theorem Based.anchor (h : Based k A B) (hk : 0 < k) (least : 5 = k.minFac)
    (n : Fintype.card G = 16) (l : L.Pentagons) (u : R.Pentagons)
    (flat : L.Flat 35) : IsRow 35 A := by
  have eq : L.label 0 ^ 35 = 1 := by
    by_contra ne
    have good := nontrivial_ratio hk least (letter_pow (L.letter 0)) ne
    have quota := h.singleton_quota hk n l u flat ne
    have small := Layout.small hk flat good
    by_cases d : R.Flat 35
    · have := Layout.small hk d good
      omega
    have high : 2 ≤ (R.vertices 35 1).card := by
      have := h.directions hk l u n
      have := L.sides_six 35 1
      have := Layout.away flat ne
      have := R.sides_one hk d
      omega
    have cap : R.tally 35 (L.label 0 ^ 35) ≤ 55 := by
      have := R.sides_two (m := 35) hk good
      have := R.ends_bound good
      unfold Layout.tally
      omega
    omega
  intro x
  change A x ^ 35 = 1
  cases es : L.site x with
  | none => rw [L.mark x es,one_pow]
  | some i => rw [L.projected es,flat i 0,eq]

/-- At least one of the two rows has no higher label left. -/
theorem Based.either (h : Based k A B) (hk : 0 < k) (least : 5 = k.minFac)
    (n : Fintype.card G = 16) (l : L.Pentagons) (u : R.Pentagons) :
    IsRow 35 A ∨ IsRow 35 B := by
  rcases h.flat hk l u n with a | b
  · exact .inl (h.anchor hk least n l u a)
  exact .inr (h.swap.anchor hk least n u l b)

end ConductorDescent.Interval.SignedEven
