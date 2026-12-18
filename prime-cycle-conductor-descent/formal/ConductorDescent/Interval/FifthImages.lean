module

public import ConductorDescent.Interval.FifthTriangle
public import ConductorDescent.Interval.SignedExpense
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# Fifth powers of the ordinary products

Each projected label on a cycle comes either from an ordinary
product or from an occurrence charged to a singleton.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

/-- Fifth powers carried by a set of directed edges. -/
@[expose]
noncomputable def Layout.values (L : Layout k A) (D : Finset (Fin 3 × Fin 3)) : Finset ℂ :=
  D.image fun e => L.label e.1 ^ 5 / L.label e.2 ^ 5

/-- Fifth powers of the terms charged to singletons. -/
@[expose]
noncomputable def bills (L : Layout k A) (R : Layout k B) (t : G) (X : Multiset ℂ) :
    Finset ℂ := powerImage 5 (X.filter fun x => x ∉ free L R t)

theorem bills_le (L : Layout k A) (R : Layout k B) (t : G) (X : Multiset ℂ) :
    (bills L R t X).card ≤ cost L R t X := by
  unfold bills powerImage cost
  exact (Multiset.toFinset_card_le _).trans_eq (Multiset.card_map _ _)

theorem labels_pay (L : Layout k A) (R : Layout k B) (t : G) (X : Multiset ℂ)
    (U : Finset ℂ) (cover : ∀ y ∈ X, y ∈ free L R t → y ^ 5 ∈ U) :
    powerImage 5 X ⊆ U ∪ bills L R t X := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hv)
  by_cases h : x ∈ free L R t
  · exact mem_union_left _ (cover x hx h)
  exact mem_union_right _ (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
    ⟨x,Multiset.mem_filter.mpr ⟨hx,h⟩,rfl⟩))

theorem Layout.ordinary (hk : 0 < k) (p : L.Pentagons) (mem : z ∈ L.core t) (ne : z ^ 5 ≠ 1) :
    ∃ i j, L.label i ^ 5 / L.label j ^ 5 = z ^ 5 ∧ i ≠ j := by
  obtain ⟨i,j,x,hx,hy,rfl⟩ := Layout.mem_core.mp mem
  have eq := L.common hk hx hy (p i) (p j)
  refine ⟨i,j,eq.symm,?_⟩
  rintro rfl
  exact ne (eq.trans (div_self (pow_ne_zero _ (L.nz hk _))))

theorem Layout.usual (hk : 0 < k) (p : L.Pentagons) (mem : z ∈ L.core t) (ne : z ^ 5 ≠ 1) :
    z ^ 5 ∈ L.values (univ : Finset (Fin 3)).offDiag := by
  obtain ⟨i,j,eq,diff⟩ := Layout.ordinary hk p mem ne
  exact mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,diff⟩,eq⟩

/-- The thirteen possible fifth powers without using a singleton. -/
@[expose]
noncomputable def usual (L : Layout k A) (R : Layout k B) : Finset ℂ :=
  insert 1 (L.values univ.offDiag ∪ R.values univ.offDiag)

omit [Group G] in
theorem usual_le (L : Layout k A) (R : Layout k B) : (usual L R).card ≤ 13 := by
  have a : (L.values univ.offDiag).card ≤ 6 := card_image_le.trans (by decide)
  have b : (R.values univ.offDiag).card ≤ 6 := card_image_le.trans (by decide)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add a b)) 1)

theorem usual_mem (hk : 0 < k) (l : L.Pentagons) (u : R.Pentagons) (h : z ∈ free L R t) :
    z ^ 5 ∈ usual L R := by
  by_cases e : z ^ 5 = 1
  · exact mem_insert.mpr (.inl e)
  rcases mem_insert.mp h with rfl | h
  · exact (e (one_pow _)).elim
  exact mem_insert_of_mem (mem_union.mpr ((mem_union.mp h).imp
    (fun a => Layout.usual hk l a e) (fun a => Layout.usual hk u a e)))

theorem Tile.cop (tile : Tile k A B t r z) (big : 7 ≤ r) : r.Coprime 5 :=
  (Nat.coprime_primes tile.prime (by decide)).mpr (by omega)

theorem Tile.fifth_size (tile : Tile k A B t r z) (hk : 0 < k) (big : 7 ≤ r) :
    (powerImage 5 (cycleBag r z)).card = r :=
  labels_exact hk tile.letter tile.prime (tile.cop big)

theorem Tile.fifth_bound (tile : Tile k A B t r z) (hk : 0 < k) (big : 7 ≤ r)
    (U : Finset ℂ) (h : ∀ x ∈ cycleBag r z, x ∈ free L R t → x ^ 5 ∈ U) :
    r ≤ U.card + cost L R t (cycleBag r z) :=
  (tile.fifth_size hk big).symm.trans_le
    ((card_le_card (labels_pay L R t _ U h)).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (bills_le _ _ _ _) _)))

end ConductorDescent.Interval.SignedEven
