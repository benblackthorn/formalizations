module

public import RFT31OrbitSumResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

attribute [local instance] Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit.primeOrbitStatement

/-- False is source A. The third-root coefficient basis is (1,u). -/
@[expose] def evenLag (d : Bool) (i : R) : ℤ :=
  match i.val with
  | 0 => 26
  | 1 => if d then 2 else -4
  | 2 => if d then -4 else 2
  | 3 => if d then 2 else -4
  | 4 => if d then 2 else -4
  | 5 => if d then -4 else 2
  | 6 => if d then -4 else 2
  | 7 => if d then -4 else 2
  | 8 => if d then -4 else 2
  | 9 => if d then 2 else -4
  | 10 => if d then 2 else -4
  | 11 => if d then -4 else 2
  | 12 => if d then 2 else -4
  | _ => 0

/-- Real coefficient table for the odd lifts of the thirteen residues. -/
@[expose] def oddReal (d : Bool) (i : R) : ℤ :=
  match i.val with
  | 0 => if d then -4 else 2
  | 1 => if d then 2 else -4
  | 2 => if d then -4 else 2
  | 3 => -1
  | 4 => -1
  | 5 => -1
  | 6 => if d then 2 else -4
  | 7 => if d then 2 else -4
  | 8 => -1
  | 9 => -1
  | 10 => -1
  | 11 => if d then -4 else 2
  | 12 => -1
  | _ => 0

/-- Signed factor three for the selected word. -/
abbrev factor (d : Bool) : ℤ := if d then 3 else -3
/-- Opposite signed contributions at residues one and minus one. -/
abbrev oddImag (d : Bool) (i : R) : ℤ :=
  (if i = 1 then factor d else 0) - (if i = -1 then factor d else 0)

/-- The lag profile agrees with the prescribed even and odd tables. -/
@[expose] def signedTable (d : Bool) (u : ℂ) (P : Time → ℂ) : Prop :=
  (∀ i, P (base i) = (evenLag d i : ℂ)) ∧
    ∀ i, P (alt i) = (oddReal d i : ℂ) + (oddImag d i : ℂ) * u

/-- Real contribution weighted by mask multiplicity and imbalance. -/
abbrev realTerm (d : Bool) (T : Finset Time) (z i : R) : ℤ :=
  if i = 0 then 0 else
    mass T (z/i) * evenLag d i + diff T (z/i) * oddReal d i

/-- Imaginary coefficient weighted by the mask imbalance. -/
abbrev imagTerm (d : Bool) (T : Finset Time) (z i : R) : ℤ :=
  if i = 0 then 0 else diff T (z/i) * oddImag d i

/-- Sum of the real contributions over the residues. -/
abbrev realSum (d : Bool) (T : Finset Time) (z : R) := ∑ i, realTerm d T z i
/-- Sum of the imaginary contributions over the residues. -/
abbrev imagSum (d : Bool) (T : Finset Time) (z : R) := ∑ i, imagTerm d T z i

/-- At nonzero residues the real sums are prescribed and the imaginary sums vanish. -/
@[expose] def flat (d : Bool) (T : Finset Time) (n : ℕ) : Prop :=
  ∀ z : R, z ≠ 0 → 13 * realSum d T z = residue T n ∧ imagSum d T z = 0

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
