module

public import ConductorDescent.Interval.BandPeriod

/-!
# A six-element source and a seven-lag support cannot coexist

Each large source fibre fills the smaller support by itself
against any one target point. Two target choices give a
period. Every hit on the larger support from a large source
then lies in a full translate of the smaller support.
-/

public section

namespace ConductorDescent.Interval.Band

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] {π : G →* Nine.Three} {S T U V : Finset G}
  {i j : Nine.Three}

/-- A large source reaches all points in one of the target fibres. -/
@[expose]
def Full (π : G →* Nine.Three) (S T U : Finset G) (i : Nine.Three) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, π y = π x * i → x⁻¹ * y ∈ U

private theorem onto_small (fill : Full π S T U i) (small : U.card = 6)
    {u : Nine.Three} (source : population π S u = 6)
    {y : G} (target : y ∈ T) (position : π y = u * i) :
    ∀ t ∈ U, ∃ x ∈ S, π x = u ∧ t = x⁻¹ * y := by
  let X := S.filter fun x => π x = u
  let f (x : G) := x⁻¹ * y
  have inside : X.image f ⊆ U := by
    refine image_subset_iff.mpr fun x hx => ?_
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact fill x a y target (b ▸ position)
  have eq : X.image f = U := by
    apply eq_of_subset_of_card_le inside
    rw [card_image_of_injective _ fun _ _ h => inv_injective (mul_right_cancel h), small]
    have same : X.card = population π S u := by unfold X population; congr 2
    exact (same.trans source).symm.le
  intro t ht
  obtain ⟨x,hx,e⟩ := mem_image.mp (show t ∈ X.image f from eq.symm ▸ ht)
  exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, e.symm⟩

private theorem targets (π : G →* Nine.Three) (T : Finset G) (v : Nine.Three)
    (large : 2 ≤ population π T v) :
    ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ π y = v ∧ π z = v := by
  let Y := T.filter fun a => π a = v
  have sz : 2 ≤ Y.card := by
    convert large using 1
    unfold Y population
    congr 2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨z,hz,ne⟩ := exists_mem_ne sz y
  exact ⟨y,(mem_filter.mp hy).1,z,(mem_filter.mp hz).1,ne.symm,
    (mem_filter.mp hy).2,(mem_filter.mp hz).2⟩

private theorem period (fill : Full π S T U i) (small : U.card = 6)
    {u : Nine.Three} (source : population π S u = 6)
    (target : ∀ v, 2 ≤ population π T v) :
    ∃ q : G, π q = 1 ∧ q ≠ 1 ∧ ∀ t ∈ U, t * q ∈ U := by
  obtain ⟨y,hy,z,hz,ne,ey,ez⟩ := targets π T (u * i) (target _)
  refine ⟨y⁻¹ * z, by rw [map_mul, map_inv, ey, ez, inv_mul_cancel],
    mt inv_mul_eq_one.mp ne, fun t ht => ?_⟩
  obtain ⟨x,hx,e,rfl⟩ := onto_small fill small source hy ey t ht
  rw [mul_assoc, mul_inv_cancel_left]
  exact fill x hx z hz (e ▸ ez)

theorem incompatible [Fintype G] (n : Fintype.card G = 27)
    (onto : Function.Surjective π) (small : U.card = 6) (big : V.card = 7)
    (source : ∃ u, population π S u = 6) (target : ∀ v, 2 ≤ population π T v)
    (fill : Full π S T U i) (cover : Full π S T V j)
    (large : ∀ t ∈ V, π t = j ∧ ∃ x ∈ S, x * t ∈ T ∧ population π S (π x) = 6) : False := by
  obtain ⟨u,h⟩ := source
  obtain ⟨q,kernel,ne,per⟩ := period fill small h target
  apply conflict n onto (U := U) (k := i⁻¹ * j) _ big kernel ne per
  intro t ht
  obtain ⟨et,x,hx,hit,six⟩ := large t ht
  obtain ⟨y,hy,_,_,_,ey,_⟩ := targets π T (π x * i) (target _)
  refine ⟨y⁻¹ * (x*t), by rw [map_mul, map_inv, map_mul, ey, et, mul_inv_rev]; group,
    ⟨x⁻¹ * y, fill x hx y hy ey, by group⟩, ?_⟩
  intro z hz
  obtain ⟨w,hw,ew,rfl⟩ := onto_small fill small six hy ey z hz
  rw [mul_assoc, mul_inv_cancel_left]
  exact cover w hw _ hit (by rw [map_mul, et, ew])

end ConductorDescent.Interval.Band
