module

public import ConductorDescent.Interval.Small.Eight.Residue
import ConductorDescent.Interval.TriangleNinth

/-!
# Both signed rows are ternary in the Klein case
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
theorem flat (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (pair : (A,B) ∈ normalizedPairs k G)
    (a : Profile k (C.tag s) (A ∘ s) D) (b : Profile k (C.tag u) (B ∘ u) E) :
    IsRow 3 A ∧ IsRow 3 B := by
  suffices IsRow 3 (A ∘ s) ∧ IsRow 3 (B ∘ u) by
    constructor
    · intro x
      obtain ⟨j,rfl⟩ := s.surjective x
      exact this.1 j
    intro x
    obtain ⟨j,rfl⟩ := u.surjective x
    exact this.2 j
  rcases C.directions ho least size pair a b with ⟨l,r⟩ | ⟨l,r⟩
  · have testSum := C.combine s ho least size pair u Triangles.cube_ne digit_zero
    rcases a.residue l with ⟨ea,va⟩ | va <;> rcases b.residue r with ⟨eb,vb⟩ | vb
    · exact ⟨ea,eb⟩
    all_goals rw [va,vb] at testSum; exfalso; revert testSum; decide
  exact ⟨a.fifth l,b.fifth r⟩

omit [Fintype Q] in
theorem form (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 8) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (s : Letters ξ A) (u : Letters ξ B)
    (cy : C.T.cyc = false) : s.n = 0 ∨ s.n = 700 ∧ Spread (C.tag s.site) := by
  obtain ⟨v,w⟩ := C.matching h ho least size pair sa sb s u
  rw [cy] at w
  rcases Index.klein v w with zero | out | ⟨dbl,sp⟩
  · exact .inl zero
  · exact (C.no_heptagon h ho least size pair sa sb s u out).elim
  exact .inr ⟨dbl,C.place s.site s.hn sp⟩

omit [Fintype Q] in
theorem split_rows (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 8) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (s : Letters ξ A) (u : Letters ξ B) :
    rowSum A = -1 ∧ rowSum B = -1 ∧ (C.T.cyc = true ∨ IsRow 3 A ∧ IsRow 3 B) := by
  cases cy : C.T.cyc
  · have f := C.form h ho least size pair sa sb s u cy
    have flip : (B,A) ∈ legendrePairs k G := ⟨pair.2.1,pair.1,swap_lags pair.2.2⟩
    have g := C.form h ho least size flip sb sa u s cy
    have l := s.sign.mp (by rcases f with w | ⟨w,_⟩ <;> omega)
    have r := u.sign.mp (by rcases g with w | ⟨w,_⟩ <;> omega)
    obtain ⟨D,a⟩ := s.profiled h pair.1 f
    obtain ⟨E,b⟩ := u.profiled h pair.2.1 g
    exact ⟨l,r,.inr (C.flat ho least size ⟨pair,l,r⟩ a b)⟩
  obtain ⟨v,w⟩ := C.matching h ho least size pair sa sb s u
  rw [cy] at w
  rcases Index.cyclic v w with ⟨l,r⟩ | out
  · exact ⟨s.sign.mp l,u.sign.mp r,.inl rfl⟩
  exact (C.no_heptagon h ho least size pair sa sb s u out.1).elim

end Chart

end ConductorDescent.Interval.Small.EightSites
