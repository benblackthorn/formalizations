module

public import ConductorDescent.Support.Nineteen.FinalBlocks
import ConductorDescent.Interval.Realization
import ConductorDescent.Support.Deletion
import ConductorDescent.Support.Ratios
import ConductorDescent.Support.Base
import ConductorDescent.Interval.PowerImages
import ConductorDescent.Boundary.Splitting

/-!
# The marked cycle in a seven–thirteen row
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Finset
open Interval.Nineteen (Pair)

variable {k : ℕ} {A B : Row} {R : Lags} {a b : ℂ}

private theorem double_direction (hk : 0 < k) (d : 7 ∣ k) (e : 13 ∣ k)
    {x y : ℂ} (hx : x ∈ roots 7) (n : x ≠ 1) (hy : y ∈ roots k)
    (hy' : deletePrimary k 13 y = 1) (m : y ≠ 1) : compositeOrder (x / y) := by
  have keep := keep_other_prime hk (by decide) e (by decide) d (by decide) hx
  have one : x / y ≠ 1 := by
    intro h
    have eq := (div_eq_one_iff_eq (letter_ne_zero hk.ne' hy)).mp h
    exact n (keep.symm.trans (eq.symm ▸ hy'))
  have z : (x / y) ^ k = 1 := by rw [div_pow,letter_of_dvd d hx,hy,div_one]
  refine ⟨nontrivial_order hk z one,?_⟩
  intro p
  have h := pow_orderOf_eq_one (x / y)
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (letter_ne_zero hk.ne' hy))] at h
  have both := congrArg (deletePrimary k 13) h
  rw [delete_pow,delete_pow,keep,hy',one_pow] at both
  have seven : orderOf (x / y) = 7 := by
    by_contra ne
    exact n (Interval.coprime_roots ((Nat.coprime_primes p (by decide)).mpr ne) both hx)
  have y7 := h.symm.trans both
  rw [seven] at y7
  exact m ((keep_other_prime hk (by decide) e (by decide) d (by decide) y7).symm.trans hy')

theorem marked_thirteen (pair : Pair k A B) (lags : InverseLags k A B R)
    (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag (completedRow A) = cycleBag 7 a + cycleBag 13 b)
    (d : 7 ∣ k) (e : 13 ∣ k) (mark : 1 ∈ cycleBag 13 b) :
    66 ≤ totalNonbase R := by
  rw [Interval.Assembly.completed] at eq
  have whole : cycleBag 7 a + (cycleBag 13 b).erase 1 = rowBag A := by
    apply (Multiset.cons_inj_right 1).mp
    rw [← Multiset.add_cons,Multiset.cons_erase mark,eq]
  have sx := card_cycleBag 7 a
  have sy : ((cycleBag 13 b).erase 1).card = 12 := by
    rw [Multiset.card_erase_of_mem mark,card_cycleBag]; rfl
  obtain ⟨S,T,dis,l,r,m,n,_⟩ := mixed_blocks pair (by decide) (by decide) ha hb
    whole.le le_rfl (Multiset.erase_le _ _) (by omega) (by omega)
  have cap := (rectangle_budget pair lags (by decide) (by decide)
    (by decide) d e dis l r).1
  rw [m,n,sx,sy] at cap
  exact cap

theorem marked_seven (pair : Pair k A B) (lags : InverseLags k A B R)
    (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag (completedRow A) = cycleBag 7 a + cycleBag 13 b)
    (d : 7 ∣ k) (e : 13 ∣ k) (phase : deletePrimary k 13 b = 1)
    (mark : 1 ∈ cycleBag 7 a) : 72 ≤ totalNonbase R := by
  rw [Interval.Assembly.completed] at eq
  have whole : (cycleBag 7 a).erase 1 + cycleBag 13 b = rowBag A := by
    apply (Multiset.cons_inj_right 1).mp
    rw [← Multiset.cons_add,Multiset.cons_erase mark,eq]
  have sx : ((cycleBag 7 a).erase 1).card = 6 := by
    rw [Multiset.card_erase_of_mem mark,card_cycleBag]; rfl
  have sy := card_cycleBag 13 b
  obtain ⟨S,T,dis,l,r,m,n,left,right⟩ := mixed_blocks pair (by decide) (by decide)
    ha hb whole.le (Multiset.erase_le _ _) le_rfl (by omega) (by omega)
  have count := composite_charge pair lags (by decide) (by decide) (by decide) d e dis l r
  rw [ratio_count] at count
  have nd : (cycleBag 7 a).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective (by decide) (letter_ne_zero pair.hk ha))
      Finset.univ.nodup
  have use : S.image A ×ˢ (T.image A).erase 1 ⊆
      ((S.image A ×ˢ T.image A).filter fun p => compositeOrder (p.1 / p.2)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem⟩,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    have u : A i ∈ (cycleBag 7 a).erase 1 := left ▸ Multiset.mem_map.mpr ⟨i,hi,rfl⟩
    have v : A j ∈ cycleBag 13 b := right ▸ Multiset.mem_map.mpr ⟨j,hj,rfl⟩
    have p : A i ∈ roots 7 :=
      (cycle_power (by decide) (Multiset.mem_of_le (Multiset.erase_le _ _) u)).trans
        ((cycle_power (by decide) mark).symm.trans (one_pow _))
    have q := deleted_equal pair.odd.pos (by decide) e (letter_ne_zero pair.hk hb)
      (cycle_power (by decide) v)
    exact double_direction pair.odd.pos d e p (fun one => nd.notMem_erase (one ▸ u))
      (pair.row j) (q.trans phase) ne
  have lower : 12 ≤ ((T.image A).erase 1).card := by
    refine le_trans ?_ pred_card_le_card_erase
    rw [card_image_of_injOn r.2.1,n,sy]
  have need := (card_le_card use).trans count
  rw [card_product,card_image_of_injOn l.2.1,m,sx] at need
  exact (Nat.mul_le_mul_left 6 lower).trans need

end Order19

end ConductorDescent.Statements
