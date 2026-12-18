module

public import ConductorDescent.Interval.NineteenCorrections

/-!
# Conservation of the two agreement totals

Sum over all nonidentity lags. Each original diagonal removes
nineteen terms and the corrections put eighteen back per row.
The resulting total forces exact balance at every lag.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

/-- A display retaining the two actual pentagon splittings. -/
structure Layout (k : ℕ) (A B : G → ℂ) extends Display k A B where
  fst : Pentagons k A
  snd : Pentagons k B

theorem layout (ko : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 19)
    (exists_pair : (legendrePairs k G).Nonempty) :
    ∃ A B : G → ℂ, Nonempty (Layout k A B) := by
  obtain ⟨A,B,h,a,b⟩ := reduce ko least size exists_pair
  obtain ⟨V⟩ := a.quartet h.hk h.row size
  obtain ⟨W⟩ := b.quartet h.hk h.swap.row size
  exact ⟨A,B,⟨⟨h,V,W⟩,a,b⟩⟩

namespace Layout

variable (J : Layout k A B)
include J

private theorem total (m : ℕ) :
    (∑ t ∈ (univ.erase 1 : Finset G), powerCount m 1 (rowBag (correctedList A B t))) + 2 =
      agreements m (rowBag A) + agreements m (rowBag B) := by
  let f (t : G) := powerCount m 1 (rowBag (correctedList A B t))
  have all : ∑ t, f t = 38 + agreements m (rowBag A) + agreements m (rowBag B) := by
    simp only [f,corrected_count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,
      J.pair.size,agreement_total J.pair.odd.pos J.pair.row,
      agreement_total J.pair.odd.pos J.pair.swap.row]
  have base : f 1 = 40 := by
    unfold f
    rw [corrected_count,power_matches J.pair.odd.pos J.pair.row,
      power_matches J.pair.odd.pos J.pair.swap.row]
    simp [J.pair.size]
  rw [← sum_erase_add _ f (mem_univ 1),base] at all
  change (∑ t ∈ univ.erase 1, f t) + 2 = _
  omega

theorem equal (ne : t ≠ 1) :
    5 * powerCount 7 1 (rowBag (correctedList A B t)) =
      powerCount 35 1 (rowBag (correctedList A B t)) := by
  have le (s : G) (hs : s ∈ univ.erase 1) := J.charge (mem_erase.mp hs).1
  apply Eq.symm
  refine (sum_eq_sum_iff_of_le le).mp ?_ t (mem_erase.mpr ⟨ne,mem_univ _⟩)
  rw [← mul_sum]
  have := J.total 7
  have := J.total 35
  have := J.fst.weight J.pair.odd.pos
  have := J.snd.weight J.pair.odd.pos
  omega

theorem mixed (ne : t ≠ 1) (pack : Packing k (rowBag (correctedList A B t)) L)
    (one : L.count 5 = 1) :
    powerCount 35 1 (rowBag (correctedList A B t)) = 40 ∧
      powerCount 7 1 (rowBag (correctedList A B t)) = 8 := by
  have := J.equal ne
  have := J.hits pack one
  have high := powerCount_le 35 1 (rowBag (correctedList A B t))
  rw [corrected_length, J.pair.size] at high
  omega

end Layout

end ConductorDescent.Interval.Nineteen
