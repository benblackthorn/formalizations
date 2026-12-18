module

public import ConductorDescent.Interval.Small.Eight.Table

/-!
# Coordinates based at the first occurrence
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]

/-- An order-four quotient in two-bit coordinates with two sites above each point. -/
structure Chart (G : Type u) (Q : Type v) [Group G] [Fintype G] [CommGroup Q] where
  /-- Multiplication table of the quotient in bit coordinates. -/
  T : Table Q
  /-- Quotient map assigning each site to one of the four fibres. -/
  π : G →* Q
  onto : Function.Surjective π
  two : ∀ x, population π univ x = 2

theorem chart (size : Fintype.card G = 8) :
    ∃ (Q : Type u) (_ : CommGroup Q) (_ : Fintype Q) (C : Chart G Q),
      C.T.cyc = true → IsCyclic G := by
  obtain ⟨Q,_,_,π,sur,n,exp⟩ := quotient size
  obtain ⟨T⟩ := table n
  have two (x : Q) : population π univ x = 2 := by
    have eq := card_quotient sur
    rw [n,size] at eq
    rw [population_equal sur]
    omega
  refine ⟨Q,inferInstance,inferInstance,⟨T,π,sur,two⟩,?_⟩
  intro cyclic
  by_contra nc
  change T.cyc = true at cyclic
  apply T.left
  simpa only [T.step,cyclic,ite_true] using exp nc T.b

namespace Chart

variable (C : Chart G Q) (s : Fin 8 ≃ G)

/-- Quotient coordinate of occurrence i relative to occurrence zero. -/
@[expose]
noncomputable def point (i : Fin 8) := (C.π (s 0))⁻¹ * C.π (s i)

/-- The two bits encoding the relative quotient coordinate of occurrence i. -/
@[expose]
noncomputable def tag (i : Fin 8) : Bool × Bool := C.T.e.symm (C.point s i)

omit [Fintype Q] in
theorem value (i : Fin 8) : C.T.e (C.tag s i) = C.point s i :=
  C.T.e.apply_symm_apply _

omit [Fintype Q] in
theorem zero : C.tag s 0 = (false,false) := by
  apply C.T.e.injective
  rw [value,point,inv_mul_cancel,C.T.base]

omit [Fintype Q] in
theorem twice (u : Bool × Bool) :
    ∑ i : Fin 8, (if C.tag s i = u then (1 : ℕ) else 0) = 2 := by
  have h := C.two (C.π (s 0) * C.T.e u)
  rw [population, card_filter] at h
  rw [← s.sum_comp] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  simp only [tag, Equiv.symm_apply_eq, point, inv_mul_eq_iff_eq_mul]

omit [Fintype Q] in
theorem ratio (i j : Fin 8) (r : Q) :
    C.π ((s i)⁻¹ * s j) = r ↔ C.T.e (C.tag s i) * r = C.T.e (C.tag s j) := by
  rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, value, value, point, point,
    mul_assoc, mul_right_inj, eq_comm]

end Chart

end ConductorDescent.Interval.Small.EightSites
