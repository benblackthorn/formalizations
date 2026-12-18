module

public import ConductorDescent.Interval.BandRead
import ConductorDescent.Interval.BandObstruction

/-!
# Excluding the mixed pair with both opposite grades

The special quotient provided by the binary cut forces
supports of six and seven. The first transmits a nontrivial
period to the second, impossible in a group of order 27.
-/

public section

namespace ConductorDescent.Interval.Band

universe u v

open Boundary Finset
open scoped Classical

open Digits

variable {G : Type u} [Group G] [Fintype G]

private theorem contradiction (n : Fintype.card G = 27)
    {π : G →* Nine.Three} (onto : Function.Surjective π)
    {a b : G → Fin 49} {ε : Bool} (h : Oriented a b shape ε)
    (mem : (left π a, right (view π ε) b) ∈ Third.pool shape)
    (sum : Third.square (left π a).1 + Third.square (right (view π ε) b).1 = 115) :
    False := by
  obtain ⟨large,i,j,first,second,x,y,z⟩ := forced mem sum
  obtain ⟨s,t⟩ := read_large large
  refine obstruction n (view_onto onto ε) s t (multiple h) (fun _ => Nat.le_add_left _ _)
    ((read_total h n onto i).trans first) ((read_total h n onto j).trans second) ?_ ?_ ?_
  · exact fun _ et => lt_of_le_of_lt
      (read_limit (b := b) (drop := false) a et (fun e => (Bool.false_ne_true e).elim)) x
  · exact fun _ et => lt_of_le_of_lt
      (read_limit (b := b) (drop := false) a et (fun e => (Bool.false_ne_true e).elim)) y
  exact fun _ et no => lt_of_le_of_lt (read_limit (drop := true) a et (fun _ => no)) z

theorem reject (n : Fintype.card G = 27) : ¬ Third.Occurs G shape := by
  rintro ⟨a,b,ε,h⟩
  obtain ⟨π,onto,eq⟩ := binary.mixed h n (by decide) (by decide)
  obtain ⟨c,d,g,mem,sum⟩ := Third.retained h n first_valid second_valid onto eq
  exact contradiction n onto g mem sum

end ConductorDescent.Interval.Band
