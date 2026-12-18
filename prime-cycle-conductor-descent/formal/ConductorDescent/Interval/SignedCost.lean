module

public import ConductorDescent.Interval.SignedLayout
public import ConductorDescent.SmallNorm.RatioDirections
import ConductorDescent.Interval.AssemblyBags

/-!
# How many terms at a lag require a singleton?

The two corrections and all products of two ordinary sites are free.
The remaining occurrences require a singleton endpoint. Each singleton
can supply at most two occurrences.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {X Y : Multiset ℂ} {t : G} {z : ℂ}

/-- Products from the three blocks without using a singleton. -/
@[expose]
noncomputable def Layout.core (L : Layout k A) (t : G) : Finset ℂ :=
  (univ.filter fun x => L.site x ≠ none ∧ L.site (x*t) ≠ none).image
    (fun x => A x * star (A (x*t)))

theorem Layout.mem_core : z ∈ L.core t ↔ ∃ i j x,
    L.site x = some i ∧ L.site (x*t) = some j ∧ A x * star (A (x*t)) = z := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    obtain ⟨_,one,two⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp one
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp two
    exact ⟨i,j,x,hi,hj,e⟩
  rintro ⟨i,j,x,hx,hy,e⟩
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,by simp [hx,hy]⟩,e⟩

/-- All the values possibly supplied without using a singleton. -/
@[expose]
noncomputable def free (L : Layout k A) (R : Layout k B) (t : G) : Finset ℂ :=
  insert 1 (L.core t ∪ R.core t)

/-- Number of occurrences whose values require a singleton. -/
@[expose]
noncomputable def cost (L : Layout k A) (R : Layout k B) (t : G) (X : Multiset ℂ) : ℕ :=
  (X.filter fun z => z ∉ free L R t).card

theorem cost_add (L : Layout k A) (R : Layout k B) (t : G) (X Y : Multiset ℂ) :
    cost L R t (X+Y) = cost L R t X + cost L R t Y := by
  simp [cost]

theorem cost_size (L : Layout k A) (R : Layout k B) (t : G) {X : Multiset ℂ}
    (nd : X.Nodup) :
    cost L R t X + (X.toFinset ∩ free L R t).card = X.card := by
  rw [cost,← Multiset.toFinset_card_of_nodup (nd.filter _),← Multiset.toFinset_card_of_nodup nd]
  have eq : (X.filter fun z => z ∉ free L R t).toFinset = X.toFinset \ free L R t := by
    ext; simp
  rw [eq,card_sdiff_add_card_inter]

private theorem pay {W : G → ℂ} (D : Layout k W) (U : Finset ℂ) (t : G)
    (sub : D.core t ⊆ U) : ((products t W).filter fun z => z ∉ U).card ≤ 2 * D.s := by
  let bad := fun x => W x * star (W (x*t)) ∉ U
  have eq : ((products t W).filter fun z => z ∉ U).card =
      (univ.filter bad).card := by
    simp [products,rowBag,Multiset.filter_map,bad]
    rfl
  let T := univ.filter fun x => D.site x = none
  let V := univ.filter fun x => D.site (x*t) = none
  have size : V.card = T.card := by
    apply card_equiv (Equiv.mulRight t)
    intro x
    simp [T,V]
  have cover : univ.filter bad ⊆ T ∪ V := by
    intro x hx
    by_contra h
    simp [T,V] at h
    exact (mem_filter.mp hx).2 (sub (mem_image.mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
  have high := (card_le_card cover).trans (card_union_le _ _)
  rw [size,← two_mul] at high
  rw [eq,← D.single]
  exact high

theorem allowance (L : Layout k A) (R : Layout k B) (t : G) :
    cost L R t (rowBag (correctedList A B t)) ≤ 2 * (L.s + R.s) := by
  have l := pay L (free L R t) t (fun _ h => mem_insert_of_mem (mem_union_left _ h))
  have r := pay R (free L R t) t (fun _ h => mem_insert_of_mem (mem_union_right _ h))
  have marks : cost L R t {1,1} = 0 := by simp [cost,free]
  rw [Assembly.corrected,cost_add,cost_add,marks,add_zero,mul_add]
  exact Nat.add_le_add l r

end ConductorDescent.Interval.SignedEven
