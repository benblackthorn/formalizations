module

public import Cyc22SquareKeelTrioTest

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

theorem silent_pair (F G H : Key → ℂ) (a b c : Key)
    (m : F a≠0) (h : wheel F G a b=0) (k : wheel F G c a=0) :
    silent F G H a b c := by
  refine ⟨G a,-F a,0,.inr (.inl (neg_ne_zero.mpr m)),?_⟩
  intro t p
  simp only [Finset.mem_insert,Finset.mem_singleton] at p
  unfold wheel at h k
  rcases p with rfl|rfl|rfl <;> unfold line3
  · ring
  · linear_combination -h
  · linear_combination k

theorem silent_of_leg (F G H : Key → ℂ) (a b c : Key)
    (r : leg F G H a b c=0) : silent F G H a b c := by
  by_cases ab : wheel F G a b=0
  · by_cases bc : wheel F G b c=0
    · by_cases ca : wheel F G c a=0
      · by_cases fa : F a=0
        · by_cases fb : F b=0
          · by_cases fc : F c=0
            · refine ⟨1,0,0,.inl one_ne_zero,?_⟩
              intro t ht
              simp only [Finset.mem_insert,Finset.mem_singleton] at ht
              rcases ht with rfl|rfl|rfl <;> simp [line3,fa,fb,fc]
            · exact (silent_shift F G H a b c).mp
                ((silent_shift F G H b c a).mp (silent_pair F G H c a b fc ca bc))
          · exact (silent_shift F G H a b c).mp (silent_pair F G H b c a fb bc ab)
        · exact silent_pair F G H a b c fa ab ca
      · apply (silent_shift F G H a b c).mp
        apply (silent_shift F G H b c a).mp
        exact silent_pivot F G H c a b ca (by rw [leg_shift F G H b c a,leg_shift,r])
    · exact (silent_shift F G H a b c).mp
        (silent_pivot F G H b c a bc (by rw [leg_shift,r]))
  · exact silent_pivot F G H a b c ab r

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
