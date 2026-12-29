module

public import Cyc22EraseFourPacket

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound

variable {p : LayerPair} {c a b d : Key} {u x y z : ℂ}

/-- If y vanished the other three columns would agree at all three noncommon rows. -/
theorem Packet.middle_ne (r : Packet p c a b d u x y z)
    (hx : x ≠ 0) (value : u = -2*x) : y ≠ 0 := by
  intro zero
  have dz : z = x := by
    calc
      _ = (u+x+y+z) + x := by rw [value, zero]; ring
      _ = _ := by rw [r.mass, zero_add]
  have ca : c ≠ a := fun h => r.slots.na (h ▸ r.slots.common)
  have cd : c ≠ d := fun h => r.slots.nd (h ▸ r.slots.common)
  obtain ⟨h, hh, nc, vary⟩ := variation p.1 c r.slots.size ca cd r.slots.ad
  have eq : (-2 * Q h c + Q h a + Q h d) * x = 0 := by
    calc
      _ = Q h c*u + Q h a*x + Q h b*y + Q h d*z := by rw [value, zero, dz]; ring
      _ = _ := r.row h hh
  obtain ⟨pa, _, pd⟩ := r.slots.signs hh
  have s := three_bits (Q_bit nc) pa pd ((mul_eq_zero.mp eq).resolve_right hx)
  exact vary ⟨(Q_read _ _ _).mp s.1, (Q_read _ _ _).mp s.2⟩

/-- At the common key the a and d signs disagree. Away from that key
the coefficients are proportional to (−2,1,2,−1), not four equal weights. -/
theorem Packet.dyads (r : Packet p c a b d u x y z) (hx : x ≠ 0)
    (value : u = -2*x) (small : Small u y) (opp : Q c a ≠ Q c d) : Located p := by
  have e := Or.resolve_left small (r.middle_ne hx value)
  have byval : y = 2*x := by
    calc
      _ = (u+y) + 2*x := by rw [value]; ring
      _ = _ := by rw [e, zero_add]
  have dz : z = -x := by
    calc
      _ = (u+x+y+z) - x := by rw [value, byval]; ring
      _ = _ := by rw [r.mass, zero_sub]
  apply paired_dyads r.slots (fun h => opp ((Q_read _ _ _).mpr h))
  intro h hh nc
  have eq : (-2*Q h c + Q h a + 2*Q h b - Q h d) * x = 0 := by
    calc
      _ = Q h c*u + Q h a*x + Q h b*y + Q h d*z := by rw [value, byval, dz]; ring
      _ = _ := r.row h hh
  obtain ⟨pa, pb, pd⟩ := r.slots.signs hh
  have s := four_bits (Q_bit nc) pa pb pd ((mul_eq_zero.mp eq).resolve_right hx)
  exact ⟨(Q_read _ _ _).mp s.1, (Q_read _ _ _).mp s.2⟩

theorem Packet.single (r : Packet p c a b d u x y z) (nu : u ≠ 0)
    (s : Solo (Q c a) (Q c b) (Q c d)) : Located p := by
  obtain ⟨pa, pb, _⟩ := r.slots.signs r.slots.common
  have value := centered pa pb s r.mass r.at_common
  have hx : x ≠ 0 := by
    intro ex
    rw [ex, mul_zero] at value
    exact nu value
  rcases r.pick with sm | sm | sm
  · have e := Or.resolve_left sm hx
    apply False.elim
    apply hx
    calc
      _ = -(u+x) := by rw [value]; ring
      _ = _ := by rw [e, neg_zero]
  · exact r.dyads hx value sm (fun eq => s.2 (eq.trans s.1.symm))
  · exact r.swap.dyads hx value sm s.2

theorem Packet.nonzero_case (r : Packet p c a b d u x y z) (nu : u ≠ 0) : Located p := by
  obtain ⟨pa, pb, pd⟩ := r.slots.signs r.slots.common
  rcases pieces pa pb pd with all | s | s | s
  · apply False.elim
    apply nu
    have eq : Q c a * u = 0 := by
      calc
        _ = Q c a * (u+x+y+z) - (Q c a*x+Q c b*y+Q c d*z) := by
          rw [← all.1, ← all.2]; ring
        _ = _ := by rw [r.mass, r.at_common, mul_zero, sub_self]
    exact (mul_eq_zero.mp eq).resolve_left (polar_ne pa)
  · exact r.single nu s
  · exact r.rotate.single nu s
  · exact r.rotate.rotate.single nu s

theorem Packet.locate (r : Packet p c a b d u x y z) : Located p := by
  by_cases zero : u = 0
  · exact r.zero_case zero
  · exact r.nonzero_case zero

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
end
