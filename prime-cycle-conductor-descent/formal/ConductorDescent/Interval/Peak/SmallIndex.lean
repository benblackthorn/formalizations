module

public import ConductorDescent.Interval.Peak.TwoParts

/-!
# The common mass cannot lie at a hole
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

variable {e f : Edge p G}

omit [Fintype G] in
theorem EdgeBox (e : Edge p G) (lo : 11 ≤ p)
    (k : ∀ ⦃x⦄, x ∈ e.left → ∀ ⦃y⦄, y ∈ e.right → x⁻¹*y ∈ K) :
    Box K e.left e.right := by
  have sz := e.sizes
  exact ⟨card_pos.mp (by omega),card_pos.mp (by omega),k⟩

theorem sparse_weight (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (s : Tight K m H B) (g : ClosedGroup H)
    (odd : Odd H.card) (huge : 5*H.card ≤ Fintype.card G)
    (tiny : 2*(K \ B).card+3 = H.card) (count : 2*m = Fintype.card G+H.card)
    (eq : e.support = K) {t : G} (ht : t ∈ K \ B) :
    cuts e.left e.right t ≤ (K \ B).card := by
  have r := EdgeBox e lo (K := K) (fun _ a _ b => eq ▸ e.hit a b)
  obtain ⟨x,hx,y,hy,d⟩ := e.product (eq.symm ▸ (mem_sdiff.mp ht).1)
  have k : x*t ∈ e.right := by rwa [← d,mul_inv_cancel_left]
  have sz := e.sizes
  have bnd := (cost s g odd r tiny ht hx k).2
  apply le_trans _ bnd
  apply card_le_card_of_injOn (fun z => z*t)
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    have c := one_piece s g odd r tiny (by omega) (by omega) ht hx k a b
    apply mem_inter.mpr
    refine ⟨b,?_⟩
    rw [ClosedGroup.member,mem_compl,← mul_assoc]
    exact fun h => (mem_sdiff.mp ht).2 (by simpa [mul_assoc] using stable s g (g.inv c) h)
  exact fun _ _ _ _ h => mul_right_cancel h

theorem no_sparse (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (s : Tight K m H B) (g : ClosedGroup H) (big : 3 < H.card)
    (huge : 5*H.card ≤ Fintype.card G) (j : Joined e f K) : False := by
  have odd := Odd.of_dvd_nat (show Odd (Fintype.card G) from ⟨2*p-1,by omega⟩) g.order
  obtain ⟨a,b⟩ := gap_size lo n j.total s g (by omega)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (K \ B).card by omega)
  have l := sparse_weight lo n s g odd huge b a j.first ht
  have r := sparse_weight lo n s g odd huge b a j.second ht
  have w := j.weight t (mem_sdiff.mp ht).1
  omega

end Rectangle

end ConductorDescent.Interval.Peak
