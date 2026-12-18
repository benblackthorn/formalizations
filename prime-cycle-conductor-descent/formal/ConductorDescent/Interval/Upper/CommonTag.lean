module

public import ConductorDescent.Interval.Upper.AlignTriple
import ConductorDescent.ShortSums.Bags

/-!
# All blocks in a mixed row have the same label
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

namespace Triple

/-- The three block phases have the same 143rd power. For blocks of
length eleven or thirteen, all entries then lie in one coset of the
143rd roots. -/
@[expose]
def Aligned (w : Triple k A) : Prop := ∀ i j, w.tag i = w.tag j

theorem pinned (two : w.TwoPrimes) (neg : w.e = 1) : w.tag 0 = 1 := by
  rcases w.layout with ⟨_, _, eq, _⟩ | ⟨e, _⟩
  · have one : (1 : ℂ) ∈ cycleBag w.q w.a :=
      eq.symm ▸ Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))
    have h := cycle_power w.qp one
    have dv : w.q ∣ 143 := by
      have a : w.q = 11 ∨ w.q = 13 := two 0
      rcases a with e | e <;> rw [e] <;> decide
    obtain ⟨r, hr⟩ := dv
    change w.a ^ 143 = 1
    rw [hr, pow_mul, ← h, one_pow, one_pow]
  omega

theorem linked (two : w.TwoPrimes) (mix : ¬ (w.q = w.r ∧ w.r = w.s))
    (edge : ∀ i l, w.width i = 11 → w.width l = 13 → w.tag i = w.tag l) :
    w.Aligned := by
  obtain ⟨i, j, diff⟩ := w.mixed_edge mix
  have exists_pair : ∃ i j, w.width i = 11 ∧ w.width j = 13 := by
    rcases two i with a | a
    · exact ⟨i, j, a, by have := two j; omega⟩
    exact ⟨j, i, by have := two j; omega, a⟩
  obtain ⟨u, v, l, r⟩ := exists_pair
  have all (i) : w.tag i = w.tag u := by
    rcases two i with x | x
    · exact (edge i v x r).trans (edge u v l r).symm
    exact (edge u i l x).symm
  exact fun a c => (all a).trans (all c).symm

end Triple

variable [Group G]

theorem Counts.swap (h : Counts k j A B) : Counts k j B A := by
  intro t ne
  obtain ⟨S, T, eq, rest⟩ := h t ne
  refine ⟨S, T, ?_, rest⟩
  rw [← eq, ShortSums.corrected_bag, ShortSums.corrected_bag, add_comm (products t A)]

theorem mixed_aligned (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (left : w.TwoPrimes) (right : v.TwoPrimes) (h : Counts k j A B)
    (mix : ¬ (w.q = w.r ∧ w.r = w.s)) : w.Aligned :=
  Triple.linked left mix fun _ _ => mixed_equal b pair left right h

end ConductorDescent.Interval.Upper
