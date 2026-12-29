module

public import Cyc22EraseFiveMasks

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
open scoped BigOperators Classical

/-- Even lift of a residue modulo eleven. -/
@[expose] def evenKey (x : Axis) : G := 12 * (x.val : G)
/-- Odd lift obtained by adding eleven to the even lift. -/
@[expose] def oddKey (x : Axis) : G := 11 + evenKey x

/-- Even lift of the first coordinate of P. -/
@[expose] def p₀ (i : Index) : G := evenKey (P i).1
/-- Even lift of the second coordinate of P. -/
@[expose] def p₁ (i : Index) : G := evenKey (P i).2.1
/-- Even lift of the third coordinate of P. -/
@[expose] def p₂ (i : Index) : G := evenKey (P i).2.2.1
/-- Even lift of the fourth coordinate of P. -/
@[expose] def p₃ (i : Index) : G := evenKey (P i).2.2.2
/-- Even lift of the first coordinate of Q. -/
@[expose] def q₀ (i : Index) : G := evenKey (Q i).1
/-- Even lift of the second coordinate of Q. -/
@[expose] def q₁ (i : Index) : G := evenKey (Q i).2.1
/-- Even lift of the third coordinate of Q. -/
@[expose] def q₂ (i : Index) : G := evenKey (Q i).2.2.1
/-- Even lift of the fourth coordinate of Q. -/
@[expose] def q₃ (i : Index) : G := evenKey (Q i).2.2.2

/-- Odd lift of the first coordinate of I. -/
@[expose] def i₀ (i : Index) : G := oddKey (I i).1
/-- Odd lift of the second coordinate of I. -/
@[expose] def i₁ (i : Index) : G := oddKey (I i).2.1
/-- Odd lift of the third coordinate of I. -/
@[expose] def i₂ (i : Index) : G := oddKey (I i).2.2.1
/-- Odd lift of the fourth coordinate of I. -/
@[expose] def i₃ (i : Index) : G := oddKey (I i).2.2.2.1
/-- Odd lift of the last coordinate of I used as the pin. -/
@[expose] def pin (i : Index) : G := oddKey (I i).2.2.2.2
/-- Even lift of the first coordinate of J. -/
@[expose] def j₀ (i : Index) : G := evenKey (J i).1
/-- Even lift of the second coordinate of J. -/
@[expose] def j₁ (i : Index) : G := evenKey (J i).2.1
/-- Even lift of the third coordinate of J. -/
@[expose] def j₂ (i : Index) : G := evenKey (J i).2.2.1
/-- Even lift of the fourth coordinate of J. -/
@[expose] def j₃ (i : Index) : G := evenKey (J i).2.2.2.1

/-- Opposite lift of the same residue modulo eleven. -/
@[expose] def other (k : G) := k + 11
/-- Odd positions in the length-twenty-two grid. -/
@[expose] def odd : Finset G := Finset.univ.filter (fun j : G => j.val % 2 = 1)
/-- Grid after removing both lifts of the first residue of Q. -/
@[expose] def after (i : Index) : Finset G := (Finset.univ.erase (q₀ i)).erase (other (q₀ i))
/-- Grid after removing both lifts of the first two residues of Q. -/
@[expose] def later (i : Index) : Finset G := ((after i).erase (q₁ i)).erase (other (q₁ i))
/-- Grid after removing both lifts of the first three residues of Q. -/
@[expose] def stage (i : Index) : Finset G := ((later i).erase (q₂ i)).erase (other (q₂ i))
/-- Grid after removing both lifts of all four residues of Q. -/
@[expose] def rest (i : Index) : Finset G := ((stage i).erase (q₃ i)).erase (other (q₃ i))

theorem sizes : ∀ i : Index, (A i).card = 11 ∧ (V i).card = 11 := by decide

theorem doubled : ∀ i : Index,
    p₀ i ∈ A i ∧ other (p₀ i) ∈ A i ∧ p₁ i ∈ A i ∧ other (p₁ i) ∈ A i ∧
    p₂ i ∈ A i ∧ other (p₂ i) ∈ A i ∧ p₃ i ∈ A i ∧ other (p₃ i) ∈ A i := by decide

theorem selected : ∀ i : Index,
    i₀ i ∈ V i ∧ i₁ i ∈ V i ∧ i₂ i ∈ V i ∧ i₃ i ∈ V i ∧ pin i ∈ V i := by decide

theorem holes : ∀ i : Index,
    j₀ i ∉ V i ∧ j₁ i ∉ V i ∧ j₂ i ∉ V i ∧ j₃ i ∉ V i := by decide

theorem slots : ∀ i : Index,
    i₀ i ∈ odd ∧ i₁ i ∈ odd ∧ i₂ i ∈ odd ∧ i₃ i ∈ odd := by decide

theorem distinct : ∀ i : Index, i₀ i ≠ i₁ i ∧ i₀ i ≠ i₂ i ∧ i₀ i ≠ i₃ i ∧
    i₁ i ≠ i₂ i ∧ i₁ i ≠ i₃ i ∧ i₂ i ≠ i₃ i := by decide

theorem short_cases : ∀ (i : Index) (j : G),
    j ∈ odd → j ∈ V i → j = i₀ i ∨ j = i₁ i ∨ j = i₂ i ∨ j = i₃ i ∨ j = pin i := by decide

theorem remove : ∀ i : Index,
    other (q₀ i) ∈ (Finset.univ.erase (q₀ i)) ∧ q₁ i ∈ after i ∧
    other (q₁ i) ∈ (after i).erase (q₁ i) ∧ q₂ i ∈ later i ∧
    other (q₂ i) ∈ (later i).erase (q₂ i) ∧ q₃ i ∈ stage i ∧
    other (q₃ i) ∈ (stage i).erase (q₃ i) := by decide

theorem missing : ∀ (i : Index) (k : G),
    k ∉ A i → k ∈ rest i → other k ∈ A i := by decide

theorem full : ∀ (i : Index) (k : G),
    k ≠ q₀ i → k ≠ other (q₀ i) → k ≠ q₁ i → k ≠ other (q₁ i) →
    k ≠ q₂ i → k ≠ other (q₂ i) → k ≠ q₃ i → k ≠ other (q₃ i) → k ∈ rest i := by decide

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
