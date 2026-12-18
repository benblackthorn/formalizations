module

public import ConductorDescent.Interval.NineteenVertices
import ConductorDescent.SmallNorm.RatioDirections

/-!
# Directed ratios on the mixed row

For a nonidentity label, at most two directed edges among the
three vertices are available. If the singleton is absent, at most
one edge is available.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

private theorem two_vertices {a : Fin 3 → ℂ} (nz : ∀ i, a i ≠ 0)
    (good : NontrivialRatio w) {D : Finset (Fin 3 × Fin 3)}
    (sub : D ⊆ directions m a w)
    (only : ∀ i ∈ D, i.1 ≠ 2 ∧ i.2 ≠ 2) : D.card ≤ 1 := by
  have prop (i) (hi : i ∈ D) : a i.1 ^ m / a i.2 ^ m = w := (mem_filter.mp (sub hi)).2
  have ne (i) (hi : i ∈ D) : i.1 ≠ i.2 := by
    intro eq
    have h := prop i hi
    rw [eq, div_self (pow_ne_zero _ (nz _))] at h
    exact good.ne h.symm
  apply card_le_one.mpr
  intro i hi j hj
  by_contra diff
  have neq : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by
    by_contra! h
    exact diff (Prod.ext h.1 h.2)
  have := ne i hi
  have := ne j hj
  have := only i hi
  have := only j hj
  apply good.diff
  conv_lhs =>
    rw [← prop i hi, inv_div, show i.2 = j.1 by omega, show i.1 = j.2 by omega]
  exact prop j hj

namespace Division

variable (P : Division k q s A)

theorem direction_cap (least : 5 = k.minFac) (t : G)
    (dq : q ∣ m) (ds : s ∣ m) (pp : p.Prime) (dp : p ∣ m)
    (hz : z ∈ roots k) (ne : z ^ m ≠ 1) :
    (hits p z (products t A)).card ≤ 2 ∧
      (P.U.card = 0 → (hits p z (products t A)).card ≤ 1) := by
  obtain ⟨a,nz,same⟩ := P.labels dq ds
  let f := fun x => (P.vertex x, P.vertex (x * t))
  let D := (directions m a (z ^ m)).filter fun i => ∃ x, f x = i
  have good := nontrivial_ratio (Nat.pos_of_ne_zero P.hk) least (letter_pow hz) ne
  have sub : D ⊆ directions m a (z ^ m) := filter_subset _ _
  have le : (hits p z (products t A)).card ≤ D.card := by
    apply hit_bound A t p z D f
    · intro x hx
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨by simp, ?_⟩, x, rfl⟩
      change a (P.vertex x) ^ m / a (P.vertex (x * t)) ^ m = z ^ m
      rw [← same, ← same, ← product_eq P.hk P.row]
      exact powered dp hx
    intro x y hx hy eq
    have diff : P.vertex x ≠ P.vertex (x * t) := by
      intro e
      have hit := powered dp hx
      rw [product_eq P.hk P.row, P.at_vertex dq ds e,
        div_self (pow_ne_zero _ (letter_ne_zero P.hk (P.row _)))] at hit
      exact ne hit.symm
    have sameSite := P.vertex_unique pp diff (congrArg Prod.fst eq)
      (congrArg Prod.snd eq) (hx.trans hy.symm)
    rw [sameSite]
  refine ⟨le.trans ((card_le_card sub).trans (triangle_directions _ nz good)), fun empty => ?_⟩
  apply le.trans (two_vertices nz good sub ?_)
  intro i hi
  obtain ⟨x,rfl⟩ := (mem_filter.mp hi).2
  have absent (y) : P.vertex y ≠ 2 := fun e =>
    notMem_empty _ (card_eq_zero.mp empty ▸ P.at_two.mp e)
  exact ⟨absent _, absent _⟩

end Division

end ConductorDescent.Interval.Nineteen
