module

public import ConductorDescent.Basic.LabelSets
public import ConductorDescent.Interval.NineteenMultiplicity
import ConductorDescent.SmallNorm.Labels

/-!
# Repeating labels among four indices

If at least three labels occur, erasing one index of a repeated
pair leaves an injective labeling. This controls the pairs whose
ratios disappear on taking a further power.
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

theorem few_doubles (a : Fin 4 → ℂ) (many : 3 ≤ (univ.image a).card) :
    (contacts a).card ≤ 2 := by
  rcases (contacts a).eq_empty_or_nonempty with zero | ⟨⟨i,j⟩,h⟩
  · simp [zero]
  obtain ⟨d,eq⟩ := mem_filter.mp h
  have diff : i ≠ j := (mem_offDiag.mp d).2.2
  let U := (univ : Finset (Fin 4)).erase i
  have here (x : Fin 4) (ne : x ≠ i) : x ∈ U := mem_erase.mpr ⟨ne,mem_univ _⟩
  have cover : univ.image a ⊆ U.image a := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    by_cases same : x = i
    · subst x
      exact mem_image.mpr ⟨j,here j diff.symm,eq.symm⟩
    exact mem_image_of_mem a (here _ same)
  have inj : Set.InjOn a ↑U := card_image_iff.mp (le_antisymm card_image_le
    ((show U.card ≤ 3 by simp [U]).trans (many.trans (card_le_card cover))))
  have sub : contacts a ⊆ {(i,j),(j,i)} := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨dxy,exy⟩ := mem_filter.mp hxy
    have ne : x ≠ y := (mem_offDiag.mp dxy).2.2
    by_cases hx : x = i
    · subst x
      have ey := inj (here y ne.symm) (here j diff.symm) (exy.symm.trans eq)
      exact mem_insert.mpr (.inl (Prod.ext rfl ey))
    by_cases hy : y = i
    · subst y
      have ex := inj (here x ne) (here j diff.symm) (exy.trans eq)
      exact mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext ex rfl)))
    exact (ne (inj (here _ hx) (here _ hy) exy)).elim
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

omit [Group G] in
theorem Quartet.powered (V : Quartet k A) (q : ℕ) :
    powerImage (5 * q) (rowBag A) ⊆ univ.image (fun i => V.label i ^ q) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
  rw [pow_mul, V.row_label]
  exact mem_image_of_mem _ (mem_univ _)

namespace Major

variable (big : Major H q)
include big

omit big in
theorem sparse_cap (b : Bool)
    (many : 3 ≤ (univ.image (fun i => H.colour b i ^ q)).card) :
    (H.bearing (ordinary H.support q)).card ≤ 14 := by
  let f := fun i => H.colour b i ^ q
  let U := (contacts f).image (Prod.mk b)
  let V := (univ : Finset (Fin 4)).offDiag.image (Prod.mk (!b))
  have sub : H.bearing (ordinary H.support q) ⊆ U ∪ V := by
    rintro ⟨d,i,j⟩ h
    obtain ⟨ok,mem⟩ := mem_filter.mp h
    have edge := (mem_product.mp ok).2
    by_cases eq : d = b
    · subst d
      have val := (in_ordinary.mp mem).2.2
      change (H.colour b i / H.colour b j) ^ q = 1 at val
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (H.nz b j))] at val
      exact mem_union.mpr (.inl (mem_image.mpr
        ⟨(i,j),mem_filter.mpr ⟨edge,val⟩,rfl⟩))
    have same : (!b) = d := by cases b <;> cases d <;> simp_all
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(i,j), edge, Prod.ext same rfl⟩))
  have left : U.card ≤ 2 := card_image_le.trans (few_doubles _ many)
  have right : V.card ≤ 12 := card_image_le.trans (by rw [offDiag_card, card_univ]; decide)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add left right)

theorem edge_cap : (H.bearing (ordinary H.support q)).card ≤ 14 := by
  by_contra! large
  obtain ⟨t,L,pack,mem⟩ := big.occurs
  obtain ⟨p,hp,lo,ne⟩ := H.other_prime pack mem big.large
  obtain ⟨pp,_,a,ha,sub⟩ := pack.part hp
  have cop : p.Coprime (5 * q) :=
    (pp.coprime_iff_not_dvd.mpr (prime_not_five pp lo)).mul_right
      ((Nat.coprime_primes pp big.prime).mpr ne)
  have low := (labels_exact H.pair.odd.pos ha pp cop).symm.trans_le
    (card_le_card (labels_mono _ sub))
  have small (b) : (univ.image (fun i => H.colour b i ^ q)).card ≤ 2 :=
    Nat.le_of_not_gt fun h => large.not_ge (sparse_cap b h)
  have high := lag_labels H.pair.odd.pos H.pair.row H.pair.swap.row
    ((card_le_card (H.left.powered q)).trans (small false))
    ((card_le_card (H.right.powered q)).trans (small true)) t
  omega

theorem impossible : False := by
  have := big.many.trans big.edge_cap
  omega

end Major

end ConductorDescent.Interval.Nineteen
