module

public import Cyc22EraseTripleMasks

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
open scoped BigOperators Classical

/-- Even lift of a residue for the triple family. -/
@[expose] def evenKey (x : Axis) : G := 12 * (x.val : G)
/-- Odd lift of a residue for the triple family. -/
@[expose] def oddKey (x : Axis) : G := 11 + evenKey x

/-- Even lift of the first P entry of the triple configuration. -/
@[expose] def p₀ (i : Index) : G := evenKey (P i).1
/-- Even lift of the second P entry of the triple configuration. -/
@[expose] def p₁ (i : Index) : G := evenKey (P i).2
/-- Even lift of the first Q entry of the triple configuration. -/
@[expose] def q₀ (i : Index) : G := evenKey (Q i).1
/-- Even lift of the second Q entry of the triple configuration. -/
@[expose] def q₁ (i : Index) : G := evenKey (Q i).2

/-- Odd lift of the first I entry of the triple configuration. -/
@[expose] def i₀ (i : Index) : G := oddKey (I i).1
/-- Odd lift of the second I entry of the triple configuration. -/
@[expose] def i₁ (i : Index) : G := oddKey (I i).2.1
/-- Odd lift of the final I entry used to pin the triple vector. -/
@[expose] def pin (i : Index) : G := oddKey (I i).2.2
/-- Even lift of the first J entry of the triple configuration. -/
@[expose] def j₀ (i : Index) : G := evenKey (J i).1
/-- Even lift of the second J entry of the triple configuration. -/
@[expose] def j₁ (i : Index) : G := evenKey (J i).2.1

/-- Opposite grid position in the triple family. -/
@[expose] def other (k : G) := k + 11
/-- Odd positions used in the triple reconstruction. -/
@[expose] def odd : Finset G := Finset.univ.filter (fun j : G => j.val % 2 = 1)
/-- Grid after the first pair of Q positions is removed in the triple case. -/
@[expose] def after (i : Index) : Finset G := (Finset.univ.erase (q₀ i)).erase (other (q₀ i))
/-- Grid outside both pairs of Q positions in the triple case. -/
@[expose] def rest (i : Index) : Finset G := ((after i).erase (q₁ i)).erase (other (q₁ i))

theorem sizes : ∀ i : Index, (A i).card = 11 ∧ (V i).card = 11 := by decide

theorem doubled : ∀ i : Index, p₀ i ∈ A i ∧ other (p₀ i) ∈ A i ∧
    p₁ i ∈ A i ∧ other (p₁ i) ∈ A i := by decide

theorem selected : ∀ i : Index,
    i₀ i ∈ V i ∧ i₁ i ∈ V i ∧ pin i ∈ V i ∧ j₀ i ∉ V i ∧ j₁ i ∉ V i := by decide

theorem slots : ∀ i : Index, i₀ i ∈ odd ∧ i₁ i ∈ odd ∧ i₀ i ≠ i₁ i := by decide

theorem short_cases : ∀ (i : Index) (j : G),
    j ∈ odd → j ∈ V i → j = i₀ i ∨ j = i₁ i ∨ j = pin i := by decide

theorem remove : ∀ i : Index,
    other (q₀ i) ∈ (Finset.univ.erase (q₀ i)) ∧ q₁ i ∈ after i ∧
    other (q₁ i) ∈ (after i).erase (q₁ i) := by decide

theorem missing : ∀ (i : Index) (k : G),
    k ∉ A i → k ∈ rest i → other k ∈ A i := by decide

theorem full : ∀ (i : Index) (k : G),
    k ≠ q₀ i → k ≠ other (q₀ i) → k ≠ q₁ i → k ≠ other (q₁ i) → k ∈ rest i := by decide

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
