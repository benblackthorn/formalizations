module

public import ConductorDescent.Interval.NineteenAvailable

/-!
# The two ordinary blocks have a common projected label

If the short and long blocks differed, each directed crossing
would have to use a cycle outside their two prime lengths.
The available counts are at most four in the negative case
and three in either positive case.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

namespace Division

variable (P : Division k q s A)

/-- All crossings between ordinary blocks have projected label one. -/
@[expose]
def Aligned : Prop :=
  ∀ x ∈ P.T, ∀ y ∈ P.S, A x ^ (q * s) = A y ^ (q * s)

theorem at_crossing {x y : G} (hx : x ∈ P.T) (hy : y ∈ P.S) (t : G) :
    cuts P.T P.S t ≤ powerCount (q * s) (A x ^ (q * s) / A y ^ (q * s)) (products t A) := by
  rw [product_sites]
  apply card_le_card
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _, by
    rw [product_eq P.hk P.row, powered (dvd_mul_left s q) (P.long.2 _ a _ hx),
      powered (dvd_mul_right q s) (P.short.2 _ b _ hy)]⟩

private theorem available_cap (h : Pair k A B)
    (pack : Packing k (rowBag (correctedList A B t)) L)
    (fixed : Fixed k (q * s) (rowBag (correctedList A B t)))
    {x y} (hx : x ∈ P.T) (hy : y ∈ P.S) (ne : A x ^ (q * s) ≠ A y ^ (q * s)) :
    cuts P.T P.S t ≤ 4 ∧ (q = 5 → cuts P.T P.S t ≤ 3) := by
  have low := P.at_crossing hx hy t
  have top := fixed.available h.hk P.ne pack (div_ne_one_of_ne ne)
  rw [corrected_power] at top
  have long := P.long_mem h pack
  have pos := List.count_pos_iff.mpr long
  rcases P.six_or_less h pack with few | six
  · omega
  have split := (h.forty pack).six six
  rcases P.shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have := split.2.1 long
    omega
  · have := split.2.1 long
    omega
  have := split.2.2 long
  omega

theorem align (h : Pair k A B)
    (fixed : ∀ t, Fixed k (q * s) (rowBag (correctedList A B t))) : P.Aligned := by
  intro x hx y hy
  by_contra diff
  have limit (t : G) (ne : t ≠ 1) :
      cuts P.T P.S t ≤ 4 ∧ (q = 5 → cuts P.T P.S t ≤ 3) := by
    obtain ⟨L,pack⟩ := h.lag ne
    exact P.available_cap h pack (fixed t) hx hy diff
  have lo := P.min_size
  have n := h.size
  rcases show q = 5 ∨ q = 7 by have m := P.shape; unfold Mixed at m; omega with l | r
  · have := capacity P.dis.symm (fun t ne => (limit t ne).2 l)
    omega
  have := capacity P.dis.symm (fun t ne => (limit t ne).1)
  omega

theorem agreements (a : P.Aligned) (t : G) :
    19 ≤ powerCount (q * s) 1 (products t A) + 2 * P.U.card := by
  have enough := P.min_size.1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.T.card by
    by_contra! e
    rw [show P.T.card = 0 by omega, zero_mul] at enough
    omega)
  have base : (P.S ∪ P.T).card ≤ powerCount (q * s) (A x ^ (q * s)) (rowBag A) := by
    rw [powerCount_row, ← card_filter]
    apply card_le_card
    intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hy with l | u
    · exact (a _ hx _ l).symm
    exact powered (dvd_mul_left _ _) (P.long.2 _ u _ hx)
  rw [card_union_of_disjoint P.dis] at base
  have := overlap_bound P.hk P.row (q * s) (A x ^ (q * s)) t
  have := P.size
  have := P.site_sum
  omega

end Division

end ConductorDescent.Interval.Nineteen
