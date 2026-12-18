module

public import ConductorDescent.Interval.Peak.SmallFiber
public import ConductorDescent.Interval.Peak.Outside

/-!
# The cost of adding an entire coset through a representation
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

variable {X Y : Finset G} {t x : G}

/-- Lift a finite subset back to coset coordinates. -/
@[expose] noncomputable def slice (A H : Finset G) (x : G) :=
  H.filter fun z => x*z ∈ A

omit [Fintype G] in
theorem slice_card (A H : Finset G) (x : G) :
    (slice A H x).card = (A ∩ ({x} * H)).card := by
  rw [← card_image_of_injective _ (show Function.Injective (x * ·) from
    fun _ _ h => mul_left_cancel h)]
  apply congrArg Finset.card
  ext y
  constructor
  · intro e
    obtain ⟨v,hv,rfl⟩ := mem_image.mp e
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨b,mem_mul.mpr ⟨x,mem_singleton_self _,v,a,rfl⟩⟩
  intro e
  obtain ⟨b,c⟩ := mem_inter.mp e
  obtain ⟨z,hz,v,hv,rfl⟩ := mem_mul.mp c
  rw [mem_singleton.mp hz] at b ⊢
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,b⟩,rfl⟩

theorem part (s : Tight K m H B) (g : ClosedGroup H) (r : Box K X Y)
    (ha : (slice X H x).Nonempty) (hb : (slice Y Bᶜ x).Nonempty) :
    Box (K \ B) (slice X H x) (slice Y Bᶜ x) := by
  refine ⟨ha,hb,?_⟩
  intro u hu v hv
  obtain ⟨a,b⟩ := mem_filter.mp hu
  obtain ⟨c,d⟩ := mem_filter.mp hv
  have e := r.edge b d
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at e
  exact mem_sdiff.mpr ⟨e,disjoint_gap s g a (mem_compl.mp c)⟩

theorem cost (s : Tight K m H B) (g : ClosedGroup H) (odd : Odd H.card)
    (r : Box K X Y) (tiny : 2*(K \ B).card+3 = H.card)
    (ht : t ∈ K \ B) (hx : x ∈ X) (hy : x*t ∈ Y) :
    4*((X ∩ ({x} * H)).card+(Y ∩ ({x} * Bᶜ)).card)+1 < 3*H.card ∧
      (Y ∩ ({x} * Bᶜ)).card ≤ (K \ B).card := by
  rw [← slice_card,← slice_card]
  have inner := part (x := x) s g r ⟨1,mem_filter.mpr ⟨g.unit,by simpa using hx⟩⟩
    ⟨t,mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp ht).2,hy⟩⟩
  refine ⟨(small_fiber inner g odd (filter_subset _ _) tiny).1,?_⟩
  obtain ⟨v,hv⟩ := inner.left
  exact card_le_card_of_injOn (v⁻¹ * ·) (fun _ h => inner.edge hv h)
    (fun _ _ _ _ e => mul_left_cancel e)

end Rectangle

end ConductorDescent.Interval.Peak
