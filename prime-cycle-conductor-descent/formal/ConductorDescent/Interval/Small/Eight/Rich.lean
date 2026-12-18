module

public import ConductorDescent.Interval.Small.Eight.Directions

/-!
# Each nonidentity direction present across the two cube profiles occurs at least three times
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]
variable {k : ℕ} {A B : G → ℂ} {ξ : ℂ}
open Boundary SmallNorm
open NineSites (probeWeight)
variable {z : ℂ} {w : Fin 3 → ZMod 3}
variable {D E : Fin 3 → ℂ} {s u : Fin 8 ≃ G} (C : Chart G Q)
open Triangles (Rich edges)

namespace Chart

omit [Fintype Q] in
theorem rich (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (pair : (A,B) ∈ normalizedPairs k G)
    (a : Profile k (C.tag s) (A ∘ s) D) (b : Profile k (C.tag u) (B ∘ u) E) : Rich D E := by
  intro d ne pos
  have rep : ∃ x ≠ (0 : ℂ), x ^ 3 = d := by
    by_cases h : 0 < (edges D d).card
    · exact a.source ho.pos.ne' h
    exact b.source ho.pos.ne' (by omega)
  obtain ⟨x,nz,rfl⟩ := rep
  have zero : ∑ i : Fin 3, (1 : Fin 3 → ZMod 3) i = 0 := by rw [Fin.sum_univ_three]; decide
  have eq := C.combine s ho least size pair u ne zero
  rw [a.count nz ne,b.count nz ne,← Nat.cast_add] at eq
  exact tripled _ pos eq

omit [Fintype Q] in
theorem directions (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (pair : (A,B) ∈ normalizedPairs k G)
    (a : Profile k (C.tag s) (A ∘ s) D) (b : Profile k (C.tag u) (B ∘ u) E) :
    IsRow 3 D ∧ IsRow 3 E ∨ IsRow 5 D ∧ IsRow 5 E :=
  Triangles.orders ho a.labels b.labels (C.rich ho least size pair a b)

end Chart

end ConductorDescent.Interval.Small.EightSites
