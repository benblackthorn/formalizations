module

import Cyc22PaleySixFieldPhase
public import Cyc22PaleySevenFourStrip

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

namespace Six

variable (r : Six) (q : C22ProjectiveRoot)

/-- List of 1-site sums for the six labelled residues. -/
@[expose] def w1 := r.v.one ++ [r.x]
/-- List of 2-site sums for the six labelled residues. -/
@[expose] def w2 := r.v.two ++ mix [r.x] r.v.one
/-- List of 3-site sums for the six labelled residues. -/
@[expose] def w3 := r.v.three ++ mix [r.x] r.v.two
/-- List of 4-site sums for the six labelled residues. -/
@[expose] def w4 := r.v.four ++ mix [r.x] r.v.three
/-- List of 5-site sums for the six labelled residues. -/
@[expose] def w5 := r.v.five ++ mix [r.x] r.v.four
/-- List of 6-site sums for the six labelled residues. -/
@[expose] def w6 := mix [r.x] r.v.five
/-- List of pairwise sums from two copies of the single-site list. -/
@[expose] def square := mix r.w1 r.w1

theorem w1_wave : readAt (capWave q) r.w1 = r.e1 (capWave q) := by
  rw [w1,read_append,Five.wave_one,readAt,readAt,add_zero,e1]

theorem w2_wave : readAt (capWave q) r.w2 = r.e2 (capWave q) := by
  rw [w2,read_append,wave_mix,Five.wave_two,Five.wave_one,readAt,readAt,add_zero,e2]
  ring

theorem w3_wave : readAt (capWave q) r.w3 = r.e3 (capWave q) := by
  rw [w3,read_append,wave_mix,Five.wave_three,Five.wave_two,readAt,readAt,add_zero,e3]
  ring

theorem w4_wave : readAt (capWave q) r.w4 = r.e4 (capWave q) := by
  rw [w4,read_append,wave_mix,Five.wave_four,Five.wave_three,readAt,readAt,add_zero,e4]
  ring

theorem w5_wave : readAt (capWave q) r.w5 = r.e5 (capWave q) := by
  rw [w5,read_append,wave_mix,Five.wave_five,Five.wave_four,readAt,readAt,add_zero,e5]
  ring

theorem w6_wave : readAt (capWave q) r.w6 = r.e6 (capWave q) := by
  rw [w6,wave_mix,Five.wave_five,readAt,readAt,add_zero,e6]
  ring

theorem square_wave : readAt (capWave q) r.square = r.e1 (capWave q)^2 := by
  rw [square,wave_mix,w1_wave,pow_two]

/-- Exact expansion of the signed evaluation. The two copies of w₂*w₁
come from the terms u*v and −(u²−v)*u. -/
@[expose] def up : List F :=
  mix r.w6 r.square ++ mix r.w6 r.w1 ++ mix r.w5 r.w2 ++ mix r.w5 r.w1 ++
    mix r.w4 r.w2 ++ r.w5 ++ mix r.w3 r.square ++ r.w4 ++ mix r.w2 r.square ++
    mix r.w2 r.w1 ++ mix r.w2 r.w1

/-- Combined exponent list for the negative terms of the six-site identity. -/
@[expose] def down : List F :=
  mix r.w6 r.w2 ++ mix r.w5 r.square ++ r.w6 ++ mix r.w4 r.square ++
    mix r.w4 r.w1 ++ mix r.w3 r.w2 ++ mix r.w3 r.w1 ++ mix r.w2 r.w2 ++
    r.w3 ++ mix r.w1 r.square ++ [0]

theorem wave (h : Hits q r) : readAt (capWave q) r.up = readAt (capWave q) r.down := by
  simp only [up,down,read_append,wave_mix,square_wave,w1_wave,w2_wave,w3_wave,
    w4_wave,w5_wave,w6_wave,readAt,capWave_zero]
  simp only [Hits,Derived.signed,Derived.a,Derived.b,Derived.c,Derived.d,
    Derived.e,Derived.f,Derived.h] at h
  linear_combination h

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
