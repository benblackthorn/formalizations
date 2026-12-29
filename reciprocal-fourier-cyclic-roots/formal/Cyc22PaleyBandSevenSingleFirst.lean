module

public import Cyc22PaleyBandSevenSingleReadout

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

open SixField

variable {A B C : F} {p : Five} {w : IntegralDual p.keys}

theorem Packet.first (P : Packet w H N b v) (hh : ∀ x ∈ H, weight A B C x = 0) :
    p.sym1 id * mu A B C N 1 = 0 := by
  have h := P.grade1 (r := 4) (by decide)
  have ha := amplitudes p w P.size
  rw [show 4+1 = 5 from rfl,P.four_zero hh (j := 1) (by decide),
    P.five_read hh (j := 0) (by decide),ha.a41] at h
  apply mul_left_cancel₀ (mul_ne_zero (show (9:F) ≠ 0 by decide) P.unit)
  linear_combination h

theorem Packet.next_cut (P : Packet w H N b v) (hh : ∀ x ∈ H, weight A B C x = 0) :
    second p * mu A B C N 2 = 0 := by
  have h := P.grade2 (r := 4) (by decide)
  have ha := amplitudes p w P.size
  rw [show 4+1 = 5 from rfl,show 4+2 = 6 from rfl,P.four_zero hh (j := 2) (by decide),
    P.five_read hh (j := 1) (by decide),P.six_read hh (j := 0) (by decide),
    ha.a41,ha.a42] at h
  apply mul_left_cancel₀ (mul_ne_zero (show (7:F) ≠ 0 by decide) P.unit)
  linear_combination h - 9*b.coeff 1*P.first hh

theorem Packet.third (P : Packet w H N b v) (hh : ∀ x ∈ H, weight A B C x = 0)
    (hs : p.sym1 id = 0) :
    p.sym3 id * (2*mu A B C N 3 + 5*A*mu A B C N 1) = 0 := by
  have ha := amplitudes p w P.size
  have h₀ := mix_recur hh N b v 0 3
  change mixAt N b v 4 3 + A*mixAt N b v 2 3 +
    B*mixAt N b v 1 3 + C*mixAt N b v 0 3 = _ at h₀
  rw [P.mass hh,P.low (r := 1) (j := 3) (by decide),
    P.low (r := 0) (j := 3) (by decide)] at h₀
  have h₂ := P.grade3 (r := 2) (by decide)
  rw [show 2+3 = 5 from rfl,ha.a23,P.five_read hh (j := 0) (by decide),
    amp_gap (show 0 < 1 by decide) (show 2+1 < p.keys.card by rw [P.size]; decide),
    amp_gap (show 0 < 2 by decide) (show 2+2 < p.keys.card by rw [P.size]; decide)] at h₂
  have h₄ := P.grade3 (r := 4) (by decide)
  rw [show 4+2 = 6 from rfl,show 4+3 = 7 from rfl,ha.a41,hs,ha.a42,ha.a43 hs,
    P.six_read hh (j := 1) (by decide),P.seven_read hh] at h₄
  apply mul_left_cancel₀ P.unit
  have char11 : (11 : F) = 0 := by decide
  linear_combination 2*h₄ + 2*A*h₂ - 2*h₀ - 14*b.coeff 1*P.next_cut hh -
    A*p.sym3 id*b.coeff 0*mu A B C N 1*char11

theorem Packet.cut (P : Packet w H N b v) (hh : ∀ x ∈ H, weight A B C x = 0) :
    JetCut p A (mu A B C N 1) (mu A B C N 2) (mu A B C N 3) :=
  ⟨P.first hh,P.next_cut hh,P.third hh⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
