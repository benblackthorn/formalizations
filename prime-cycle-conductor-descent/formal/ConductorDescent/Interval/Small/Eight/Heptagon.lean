module

public import ConductorDescent.Interval.Small.Eight.ThreeHits

/-!
# Excluding a heptagon in a nonidentity coset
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

namespace Chart

variable (C : Chart G Q)

omit [Fintype Q] in
include C in
theorem no_heptagon (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 8) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (s : Letters ξ A) (u : Letters ξ B) : s.n ≠ 716 := by
  intro eq
  have pos : rowSum A = 1 := sa.resolve_left (fun e => by have := s.sign.mpr e; omega)
  obtain ⟨t,nt,ker⟩ := C.shift
  have need : hits B t (s.a ^ 105) = 2 ∨ 4 ≤ hits B t (s.a ^ 105) := by
    have len := restriction ho least size pair sb pos nt (s.legal pair.1 eq) s.sep.1
    dsimp only at len
    rw [s.one_hit h ho pair.1 eq nt] at len
    omega
  have other : u.n ≠ 716 := by
    intro r
    have few := u.at_most_one h ho pair.2.1 r nt s.sep.1
    omega
  obtain ⟨v,w⟩ := C.matching h ho least size pair sa sb s u
  cases cy : C.T.cyc
  · rw [cy] at w
    have first := Index.klein (by rw [v,neg_neg] :
      (C.index u.site u.hn).coarse = -(C.index s.site s.hn).coarse)
      (by rw [w,neg_neg])
    rcases first with zero | seven | ⟨dbl,sp⟩
    · have none := u.zero_hits (t := t) h zero s.sep.1
      omega
    · exact other seven
    · have bound := u.three_hits C h ho pair.2.1 dbl (C.place u.site u.hn sp) nt ker s.sep.1
      omega
  · rw [cy] at w
    rcases Index.cyclic v w with both | both
    · have le : s.n ≤ 700 := both.1
      omega
    exact other both.2

end Chart

end ConductorDescent.Interval.Small.EightSites
