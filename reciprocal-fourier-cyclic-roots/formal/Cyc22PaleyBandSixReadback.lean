module

public import Cyc22PaleyBandSixEven
public import Cyc22PaleyBandSixOdd
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

/-- Packing of two key sets in either parity order. -/
@[expose] def facing (X Y : Keys) : Bool → Shore
  | false => pack X Y
  | true => pack Y X

theorem facing_stats (X Y : Keys) (b : Bool) :
    (facing X Y b).card = X.card + Y.card ∧
    majority (facing X Y b) = max X.card Y.card ∧
    doubles (facing X Y b) = (X ∩ Y).card := by
  rw [← key_majority,← key_inter]
  cases b <;> simp only [facing,pack_size,pack_even,pack_odd]
  all_goals simp [add_comm,max_comm,Finset.inter_comm]

theorem facing_eq {X Y X' Y' : Keys} {b b' : Bool}
    (h : Y.card < X.card) (h' : Y'.card < X'.card)
    (he : facing X Y b = facing X' Y' b') :
    X = X' ∧ Y = Y' ∧ b = b' := by
  have a := congrArg (fun U => keys U 0) he
  have d := congrArg (fun U => keys U 1) he
  cases b <;> cases b' <;> simp only [facing,pack_even,pack_odd] at a d
  · exact ⟨a,d,rfl⟩
  · rw [a,d] at h
    omega
  · rw [a,d] at h
    omega
  · exact ⟨d,a,rfl⟩

theorem signed_positive {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (v : ChannelsAt q X Y C D A B) (b c : Bool) :
    0 < loss q (sites (facing X Y b,facing C D c)) := by
  cases b <;> cases c
  · apply positive_of_channels (A := A) (B := B)
    simpa only [facing,pack_even,pack_odd] using v
  · apply positive_of_channels (A := A) (B := -B)
    simpa only [facing,pack_even,pack_odd] using v.exchange
  · apply positive_of_channels (A := B) (B := A)
    simpa only [facing,pack_even,pack_odd] using v.swap
  · apply positive_of_channels (A := B) (B := -A)
    simpa only [facing,pack_even,pack_odd] using v.swap.exchange

theorem arms_count (z : F) {i j : Fin 5} (h : i ≠ j) : (arms z i j).card = 4 := by
  rw [arms,Finset.card_union_of_disjoint (four_pair_disjoint z h),
    four_wings_size,four_wings_size]

theorem arms_out (z : F) (i j : Fin 5) : z ∉ arms z i j :=
  fun h => (Finset.mem_union.mp h).elim (four_outside z i) (four_outside z j)

theorem arms_off (z : F) {i j l : Fin 5} (hi : l ≠ i) (hj : l ≠ j) :
    (arms z i j ∩ fourWings z l).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.ext
  intro a
  constructor
  · intro ha
    obtain ⟨hm,hl⟩ := Finset.mem_inter.mp ha
    exact ((Finset.mem_union.mp hm).elim (Finset.disjoint_left.mp (four_pair_disjoint z hi) hl)
      (Finset.disjoint_left.mp (four_pair_disjoint z hj) hl)).elim
  · simp

theorem triples_meet (z : F) {i j : Fin 5} (h : i ≠ j) :
    (fourTriple z i ∩ fourTriple z j).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨z,?_⟩
  ext x
  simp only [fourTriple,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hx|hx,hy|hy⟩
    · exact hx
    · exact hx
    · exact hy
    · exact (Finset.disjoint_left.mp (four_pair_disjoint z h) hx hy).elim
  · exact fun e => ⟨.inl e,.inl e⟩

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
