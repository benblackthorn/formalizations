module

public import Cyc22BandEight64FullSignedWords
public import Cyc22BandEight64FullSignedJoint
import Cyc22BandEight64NoHoleUnequalRecover

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {U V : Shore} {a : Fin 2}

theorem oriented_six_four (hu : U.card = 8) (hv : V.card = 8)
    (six : majority U = 6) (four : majority V = 4) :
    ∃ a : Fin 2, ∃ L : Orders U V a,
      L.step ∈ sectionSteps := by
  obtain ⟨a,hx,hy⟩ : ∃ b : Fin 2, (keys U b).card = 6 ∧ (keys U (opp b)).card = 2 := by
    obtain ⟨sum,big,_⟩ := ConstantRows.oriented_sizes U 0
    rw [hu] at sum
    rw [six] at big
    rcases le_total (keys U (opp 0)).card (keys U 0).card with h | h
    · rw [max_eq_left h] at big
      exact ⟨0,big,by omega⟩
    · rw [max_eq_right h] at big
      refine ⟨opp 0,big,?_⟩
      rw [show opp (opp (0 : Fin 2)) = 0 by decide]
      omega
  obtain ⟨sum,big,_⟩ := ConstantRows.oriented_sizes V 0
  rw [hv,show opp (0 : Fin 2) = 1 by decide] at sum
  rw [four,show opp (0 : Fin 2) = 1 by decide] at big
  obtain ⟨hp,hn⟩ := max_le_iff.mp big.le
  obtain ⟨L,s⟩ := Orders.oriented (U := U) (V := V) (a := a) hx hy (by omega) (by omega)
  exact ⟨a,L,s⟩

/-- Retain the short step even when one or both of the short keys
are absent from the long row set. -/
theorem reconstruct (L : Orders U V a) (small : L.step ∈ sectionSteps)
    {d : K} (hd : d ≠ 0) {l : Fin 67} (h : AtAddress L d l) :
    ∃ w : Ticket, w.pair = (U,V) ∧ w.2 = l := by
  let w : Ticket := ((a,L.mid,⟨L.step,small⟩,L.center,
    ⟨d,Finset.mem_erase.mpr ⟨hd,Finset.mem_univ _⟩⟩),l)
  refine ⟨w,Prod.ext ?_ ?_,rfl⟩
  · change w.row = U
    apply by_keys
    intro b
    rcases fork b a with e | e
    · rw [e]
      change keys w.row w.bit = keys U a
      rw [w.long,L.long_mount,h.rows]

    · rw [e]
      exact w.short.trans L.short_mount.symm
  · change w.col = V
    apply by_keys
    intro b
    rcases bits b with rfl | rfl
    · rw [w.even,scaled_even L d hd,h.even]

    · rw [w.odd,scaled_odd L d hd,h.odd]

/-- Conversely every lift of each of the 67 joint addresses
recovers the same normalized entries at its own nonzero scale. -/
theorem Ticket.recover (w : Ticket) :
    ∃ L : Orders w.row w.col w.bit, AtAddress L w.slope w.2 := by
  obtain ⟨_,_,_,hp,hn⟩ := w.col_shape
  obtain ⟨L,small⟩ := Orders.oriented w.long_size w.short_size hp hn
  obtain ⟨hz,hd⟩ := short_unique small w.dmem (L.short_mount.symm.trans w.short)
  have hc : L.center = w.center := mul_left_cancel₀ (by decide : (4 : K) ≠ 0)
    (L.center_sum.trans w.sum_even)
  have hx := L.long_mount
  have ep := scaled_even L w.slope w.sne
  have en := scaled_odd L w.slope w.sne
  rw [w.long,hz,hd] at hx
  rw [w.even,hc] at ep
  rw [w.odd,hc] at en
  exact ⟨L,⟨mount_injective _ _ w.dne hx.symm,mount_injective _ _ w.sne ep.symm,
    mount_injective _ _ w.sne en.symm⟩⟩

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
