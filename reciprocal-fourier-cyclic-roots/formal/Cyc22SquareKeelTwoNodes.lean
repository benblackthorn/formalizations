module

public import Cyc22SquareKeelCofactorPair

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem meet_pair {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {R : Harbor.Trine} (h : Harbor.separates R) (v : Key → ℂ) :
    (∀ t∈Pair.Y,Harbor.tune (W q) (row3 R) v t=0) ↔
    ∃ w, v R.a=w*chord (W q) R.b R.c ∧ v R.b=w*chord (W q) R.c R.a ∧
      v R.c=w*chord (W q) R.a R.b := by
  have np : W q R.a*W q (-R.b)-W q R.b*W q (-R.a)≠0 :=
    by rw [← chord_read hq]; exact chord_live hq h.1
  rw [chord_read hq R.a R.b,chord_read hq R.b R.c,chord_read hq R.c R.a,
    ← cofactor_law np]
  have s : Pair.Y=({1,-1}:Finset Key) := by decide
  rw [s]
  have e : ∀ t,Harbor.tune (W q) (row3 R) v t =
      v R.a*W q (R.a*t)+v R.b*W q (R.b*t)+v R.c*W q (R.c*t) :=
    fun t => sum3 h (fun y => v y*W q (y*t))
  constructor
  · intro p
    exact ⟨by simpa [e] using p 1 (by simp),by simpa [e] using p (-1) (by simp)⟩
  · rintro ⟨a,b⟩ t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · simpa [e] using a
    · simpa [e] using b

/-- Three-term combination of the burst columns for a trine. -/
@[expose] def chordColumn {R : Type} [CommRing R] (f : Key → R)
    (N : Finset Key) (Y : Harbor.Trine) :=
  line3 (burst f N Y.a) (burst f N Y.b) (burst f N Y.c)
    (chord f Y.b Y.c) (chord f Y.c Y.a) (chord f Y.a Y.b)

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
