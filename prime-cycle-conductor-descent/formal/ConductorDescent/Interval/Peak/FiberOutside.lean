module

public import ConductorDescent.Interval.Peak.SmallIndex

/-!
# A whole row cannot lie in one opposite coset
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

variable {e : Edge p G}

omit [Fintype G] in
theorem one_coset (s : Tight K m H B) (g : ClosedGroup H) (c : B.card = H.card)
    {u v : G} (a : u ∈ B) (b : v ∈ B) : u*v⁻¹ ∈ H := by
  have sub : H*{v} ⊆ B := by
    intro x hx
    obtain ⟨r,hr,t,ht,rfl⟩ := mem_mul.mp hx
    rw [mem_singleton.mp ht]
    exact stable s g hr b
  have eq := eq_of_subset_of_card_le sub (by rw [card_mul_singleton,c])
  obtain ⟨w,hw,t,ht,d⟩ := mem_mul.mp (show u ∈ H*{v} from eq.symm ▸ a)
  rwa [← d,mem_singleton.mp ht,mul_inv_cancel_right]

theorem outside_point (s : Tight K m H B) (g : ClosedGroup H) (c : B.card = H.card)
    (eq : e.support = K) (few : (K \ B).card < e.right.card) (hole : (K \ B).Nonempty)
    (x : G) : (slice e.right Bᶜ x).Nonempty := by
  obtain ⟨t,ht⟩ := hole
  obtain ⟨u,hu,y,hy,r⟩ := e.product (eq.symm ▸ (mem_sdiff.mp ht).1)
  have exists_near : ∃ v ∈ e.right, u⁻¹*v ∈ B := by
    by_contra! bad
    have le : e.right.card ≤ (K \ B).card := by
      refine card_le_card_of_injOn (u⁻¹ * ·) (fun v hv => mem_sdiff.mpr ⟨?_,bad v hv⟩)
        (fun _ _ _ _ a => mul_left_cancel a)
      rw [← eq]
      exact e.hit hu hv
    omega
  obtain ⟨v,hv,j⟩ := exists_near
  by_contra no
  have all : ∀ z ∈ e.right, x⁻¹*z ∈ B := by
    intro z hz
    by_contra k
    exact no ⟨_,mem_filter.mpr ⟨mem_compl.mpr k,by simpa using hz⟩⟩
  have h := one_coset s g c j (all v hv)
  rw [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right] at h
  apply (mem_sdiff.mp ht).2
  rw [← r]
  simpa [mul_assoc] using stable s g h (all y hy)

theorem slice_inter (A B : Finset G) (x : G) :
    (slice A B x).card + (slice A Bᶜ x).card = A.card := by
  rw [slice_card,slice_card]
  have eq : ({x} : Finset G)*Bᶜ = ({x}*B)ᶜ := by
    ext y
    rw [ClosedGroup.member,mem_compl,mem_compl,ClosedGroup.member]
  rw [eq,← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]

end Rectangle

end ConductorDescent.Interval.Peak
