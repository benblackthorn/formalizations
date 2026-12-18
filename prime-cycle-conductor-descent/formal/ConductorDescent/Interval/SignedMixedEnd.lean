module

public import ConductorDescent.Interval.SignedAlignment
import ConductorDescent.Interval.SignedEighteen
public import ConductorDescent.Interval.SignedSixteen

/-!
# End of the case of two mixed rows

The marked occurrence determines the common label, including when
that occurrence has been removed. The two rows now lie in the
thirty-fifth roots, so the coordinate counts apply directly.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k p q : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}

theorem Negative.base (r : Negative k p 7 A) (five : p = 5 ∨ p = 7)
    (same : ∀ x y, A x ^ 35 = A y ^ 35) : IsRow 35 A := by
  obtain ⟨_,x,_,_,⟨_,_,y,_,z,_,rfl⟩,eq⟩ := r
  have mark := congrArg (powerCount 35 1) eq
  have one : powerCount 35 1 {1} = 1 := by simp [powerCount]
  have many : 0 < powerCount 35 1 (rowBag A) := by
    rcases five with rfl | rfl <;>
      simp only [powerCount_add,one,count_full (by decide : Nat.Prime 5) (by decide : 5 ∣ 35),
        count_full (by decide : Nat.Prime 7) (by decide : 7 ∣ 35)] at mark <;>
      split_ifs at mark <;> omega
  obtain ⟨z,hz,e⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp many)
  obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hz
  exact fun w => (same w v).trans e

theorem Eighteen.base (r : Eighteen k A) (same : ∀ x y, A x ^ 35 = A y ^ 35) :
    IsRow 35 A := by
  rcases r with neg | ⟨X,eq,_⟩
  · exact neg.base (.inr rfl) same
  obtain ⟨x,_,e⟩ := Multiset.mem_map.mp (show 1 ∈ rowBag A by simp [eq])
  intro y
  change A y ^ 35 = 1
  rw [same y x,e,one_pow]

variable [Group G]

/-- At order eighteen with least prime five, two signed triples are
incompatible with a cycle decomposition at every nonidentity lag. -/
theorem mixed_eighteen (hk : 0 < k) (least : 5 = k.minFac) (n : Fintype.card G = 18)
    (left : IsRow k A) (right : IsRow k B) (l : Eighteen k A) (r : Eighteen k B)
    (tiles : Tiled k A B) : False := by
  obtain ⟨L⟩ := l.place hk n left
  obtain ⟨R⟩ := r.place hk n right
  have x : L.p ≠ L.q := by have h := L.shape; unfold Shape at h; omega
  have y : R.p ≠ R.q := by have h := R.shape; unfold Shape at h; omega
  exact exclude_eighteen hk n l r (short_of_mixed L R hk least tiles (.inl x))
    (l.base (confine L R hk least tiles x y)) (r.base (confine R L hk least tiles.swap y x))

/-- With both rows negative at sixteen, the seventh power suffices. -/
theorem both_negative {L : Layout k A} {R : Layout k B} (hk : 0 < k)
    (least : 5 = k.minFac) (n : Fintype.card G = 16) (l : Negative k 5 7 A)
    (r : Negative k 5 7 B) (x : L.s = 0) (y : R.s = 0) (tiles : Tiled k A B) : False := by
  have left := l.base (.inl rfl) (L.confine_neg R hk least tiles x)
  have right := r.base (.inl rfl) (R.confine_neg L hk least tiles.swap y)
  have mix : L.p ≠ L.q := by have h := L.shape; unfold Shape at h; omega
  exact exclude_negative hk n (.inl l) (.inl r) (short_of_mixed L R hk least tiles (.inl mix))
    (.inl l) (dvd_refl 7) (by decide)
    (fun i => by rw [← pow_mul]; exact left i) (fun i => by rw [← pow_mul]; exact right i)

end ConductorDescent.Interval.SignedEven
