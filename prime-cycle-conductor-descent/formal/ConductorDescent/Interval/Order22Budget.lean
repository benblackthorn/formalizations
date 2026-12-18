module

public import ConductorDescent.Interval.Order22Edges
import ConductorDescent.Interval.TimeAlign

/-!
# An edge budget for each nonidentity ratio

With no full edge, at least three singleton edges are needed.
One full edge and at most one singleton edge would require
repeated complete alignment of the same seven-sets.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

open SmallNorm

/-- The number of edges in E with the prescribed ratio. -/
@[expose]
noncomputable def freq (f : Edge 4 4 → ℂ) (E : Finset (Edge 4 4)) (z : ℂ) : ℕ :=
  (E.filter fun e => f e = z).card

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {U : Table A} {V : Table B} {z : ℂ}

private theorem rare (U : Table A) (V : Table B) (z : ℂ) (t : G) :
    supplied U V outer z t ≤ freq (edgeRatio U V) outer z := by
  rw [supplied, freq, ← mul_one (card _), ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro e he
  have := (sizes U V).2 e (mem_filter.mp he).1
  have := cuts_sizes (ends U V e).1 (ends U V e).2 t
  omega

private theorem total (U : Table A) (V : Table B) (z : ℂ) :
    ∑ t ∈ univ.erase (1 : G), supplied U V outer z t = freq (edgeRatio U V) outer z * 7 := by
  rw [freq, ← smul_eq_mul, ← sum_const]
  unfold supplied
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have mem := (mem_filter.mp he).1
  have dis := ends_disjoint U V (mem_sdiff.mp mem).1
  rw [cuts_off dis]
  rcases (sizes U V).2 e mem with ⟨l, r⟩ | ⟨l, r⟩ <;> rw [l, r]

theorem budget (hk : k ≠ 0) (n : Fintype.card G = 22) (pair : (A, B) ∈ legendrePairs k G)
    (U : Table A) (V : Table B) (ne : z ≠ 1)
    (count : ∀ t : G, t ≠ 1 → powerCount 7 z (rowBag (correctedList A B t)) % 7 = 1) :
    6 ≤ 3 * freq (edgeRatio U V) inner z + 2 * freq (edgeRatio U V) outer z := by
  by_contra! small
  have form (t : G) (ht : t ≠ 1) :
      (supplied U V inner z t + supplied U V outer z t) % 7 = 1 := by
    rw [← decomposition hk pair U V ne]
    exact count t ht
  rcases show freq (edgeRatio U V) inner z = 0 ∨ freq (edgeRatio U V) inner z = 1 by
    omega with zero | one
  · have all (t : G) (ht : t ∈ univ.erase (1 : G)) : supplied U V outer z t = 1 := by
      have := form t (mem_erase.mp ht).1
      have eq : supplied U V inner z t = 0 := by
        rw [supplied, card_eq_zero.mp zero, sum_empty]
      have := rare U V z t
      omega
    have sum := total U V z
    rw [sum_congr rfl all, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _),
      card_univ, n] at sum
    omega
  obtain ⟨e, eq⟩ := card_eq_one.mp one
  have mem : e ∈ inner := (mem_filter.mp (eq.symm ▸ mem_singleton_self e :
    e ∈ inner.filter fun e => edgeRatio U V e = z)).1
  obtain ⟨l, r⟩ := (sizes U V).1 e mem
  have dis := ends_disjoint U V ((by decide : inner ⊆ edges 4 4) mem)
  apply no_sparse_below (by omega) (by rw [n]; decide) dis l.le r.le (by rw [l, r]; decide)
  intro t ht
  have h := form t ht
  rw [supplied, eq, sum_singleton] at h
  have := (cuts_sizes (ends U V e).1 (ends U V e).2 t).1
  have := rare U V z t
  omega

end ConductorDescent.Interval.Order22
