module

public import ConductorDescent.Interval.Peak.Slide

/-!
# Counting cosets on either side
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

/-- A finite subgroup written as a finset. -/
structure ClosedGroup (H : Finset G) : Prop where
  unit : 1 ∈ H
  mul : ∀ ⦃x⦄, x ∈ H → ∀ ⦃y⦄, y ∈ H → x*y ∈ H
  inv : ∀ ⦃x⦄, x ∈ H → x⁻¹ ∈ H

namespace ClosedGroup

/-- Regard the finite set H with its closure laws as a subgroup of G. -/
@[expose]
def subgroup (b : ClosedGroup H) : Subgroup G where
  carrier := H
  one_mem' := b.unit
  mul_mem' := fun x y => b.mul x y
  inv_mem' := fun x => b.inv x

omit [Fintype G] in
theorem suborder (b : ClosedGroup H) : Nat.card b.subgroup = H.card := by
  change Nat.card (H : Set G) = H.card
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_coe H

theorem order (b : ClosedGroup H) : H.card ∣ Fintype.card G := by
  have h := b.subgroup.card_subgroup_dvd_card
  rwa [b.suborder,Nat.card_eq_fintype_card] at h

omit [Fintype G] in
theorem positive (b : ClosedGroup H) : 0 < H.card := card_pos.mpr ⟨_,b.unit⟩

omit [Fintype G] in
theorem dvd (b : ClosedGroup H) (e : ∀ ⦃x⦄, x ∈ A → ∀ ⦃u⦄, u ∈ H → x*u ∈ A) :
    H.card ∣ A.card := by
  have eq : (A : Set G) * (b.subgroup : Set G) = A := by
    ext x
    constructor
    · rintro ⟨y,hy,u,hu,rfl⟩
      exact e hy hu
    · intro hx
      exact ⟨x,hx,1,b.unit,mul_one x⟩
  have h := b.subgroup.card_mul_eq_card_subgroup_mul_card_quotient (A : Set G)
  rw [eq,b.suborder] at h
  have card : Nat.card (A : Set G) = A.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe A
  rw [card] at h
  exact ⟨_,h⟩

omit [Fintype G] in
theorem dvd' (b : ClosedGroup H) (e : ∀ ⦃u⦄, u ∈ H → ∀ ⦃x⦄, x ∈ A → u*x ∈ A) :
    H.card ∣ A.card := by
  rw [← card_inv A]
  apply b.dvd
  intro x hx u hu
  obtain ⟨v,hv,rfl⟩ := mem_inv.mp hx
  exact mem_inv.mpr ⟨_, e (b.inv hu) hv,by rw [mul_inv_rev,inv_inv]⟩

omit [Fintype G] in
theorem right (b : ClosedGroup H) (A : Finset G) : H.card ∣ (A*H).card := by
  refine b.dvd ?_
  intro x hx u hu
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
  exact mem_mul.mpr ⟨y,hy,z*u,b.mul hz hu,(mul_assoc _ _ _).symm⟩

omit [Fintype G] in
theorem inside (b : ClosedGroup H) (A : Finset G) : A ⊆ A*H :=
  fun x hx => mem_mul.mpr ⟨x,hx,1,b.unit,mul_one _⟩

omit [Fintype G] in
theorem inside' (b : ClosedGroup H) (A : Finset G) : A ⊆ H*A :=
  fun x hx => mem_mul.mpr ⟨1,b.unit,x,hx,one_mul _⟩

omit [Fintype G] in
theorem member {x y : G} : y ∈ ({x} : Finset G)*H ↔ x⁻¹*y ∈ H := by
  constructor
  · intro e
    obtain ⟨z,hz,t,ht,rfl⟩ := mem_mul.mp e
    rwa [mem_singleton.mp hz,inv_mul_cancel_left]
  intro e
  exact mem_mul.mpr ⟨x,mem_singleton_self _,_,e,mul_inv_cancel_left _ _⟩

omit [Fintype G] in
theorem coset (b : ClosedGroup H) {x y : G} (e : x⁻¹ * y ∈ H) :
    ({x} : Finset G)*H = {y}*H := by
  ext z
  rw [member,member]
  exact ⟨fun a => by simpa [mul_assoc] using b.mul (b.inv e) a,
    fun a => by simpa [mul_assoc] using b.mul e a⟩

end ClosedGroup

end Rectangle

end ConductorDescent.Interval.Peak
