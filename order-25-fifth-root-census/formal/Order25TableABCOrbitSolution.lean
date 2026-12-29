module

public import Order25TableABCOrbitStatement
import Order25TableABCIndexedRows

/-! Verify the orbit-size column and test the effect of exchanging the cubic labels. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Spectra.TableABC

open LegendrePairs.Order25.FifthCensus.ProfileData (F Phases orbit plain)
open LegendrePairs.Order25.FifthCensus.SixTables (code member)
open LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
  (axes sparse tableOrbitSize table_abc_indexed_row tableBothPage_card)

private theorem physicalOffset (n : Fin 6) :
    (fun s k : F => member n (s,0) (k,0)) =
      axes (sparse (code n).1 (code n).2.1 (code n).2.2) := by
  funext s k
  change (0 : F)*k + s*0 +
          s^2*k^2*((code n).1 + (code n).2.1*s + (code n).2.2*k) =
      (code n).1*s^2*k^2 + (code n).2.1*s^3*k^2 + (code n).2.2*s^2*k^3
  ring

theorem printedOrbitSizes : printedOrbitSizeClaim := by
  intro n
  change Nat.card {q : Phases plain //
    q ∈ orbit plain (fun s k => member n (s,0) (k,0))} = tableOrbitSize n
  rw [physicalOffset n]
  exact (table_abc_indexed_row n).1

/-- Read the two original page orbits at the row-cubic and both-cubic labels. -/
theorem printedOrbitSizes_instance :
    Nat.card (PrintedMemberPageOrbit (3 : Fin 6)) = 20 ∧
    Nat.card (PrintedMemberPageOrbit (5 : Fin 6)) = 80 := by
  refine ⟨printedOrbitSizes (3 : Fin 6), ?_⟩
  change Nat.card {q : Phases plain //
    q ∈ orbit plain (fun s k => member (5 : Fin 6) (s,0) (k,0))} = 80
  rw [physicalOffset (5 : Fin 6)]
  exact (table_abc_indexed_row (5 : Fin 6)).1

/-- Exchanging the two labels preserves the sum and the multiset. The
both-cubic page count rules it out without using the indexed row or the
conformance. The comparison uses the same physical offset identity. -/
theorem cubic_orbit_exchange_refuted :
    ¬ (∀ n : Fin 6, Nat.card (PrintedMemberPageOrbit n) =
      (if n = 0 then 1 else if n = 1 ∨ n = 2 then 2 else if n = 3 then 80 else 20)) := by
  intro swapped
  have claimed : Nat.card (PrintedMemberPageOrbit (5 : Fin 6)) = 20 :=
    swapped (5 : Fin 6)
  have actual : Nat.card (PrintedMemberPageOrbit (5 : Fin 6)) = 80 := by
    change Nat.card {q : Phases plain //
      q ∈ orbit plain (fun s k => member (5 : Fin 6) (s,0) (k,0))} = 80
    have hcode : code (5 : Fin 6) = (0,1,1) := by decide
    rw [physicalOffset (5 : Fin 6), hcode]
    exact tableBothPage_card
  exact (by decide : (80 : ℕ) ≠ 20) (actual.symm.trans claimed)

end LegendrePairs.Order25.FifthCensus.Spectra.TableABC
