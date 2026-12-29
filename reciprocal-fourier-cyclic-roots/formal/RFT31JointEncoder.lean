module

public import RFT31RigidHistogram

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

open RigidTrace

/-- Multiplicity of a phase in a word. -/
noncomputable abbrev column (w : Word) (d : Phase) : ℤ :=
  bins w (fun _ => 1) d

/-- Joint histogram plus two at the constant coefficient. -/
noncomputable abbrev cells (x : Pair) (h : Time) (d : Phase) : ℤ :=
  column (difference (x false) h) d + column (difference (x true) h) d +
    (if d = 0 then 2 else 0)

/-- Value of the ninth cyclotomic polynomial at 64. -/
abbrev modulus64 : ℤ := 68719738881

/-- Base-64 sum recording the multiplicities of the nine phases. -/
noncomputable abbrev radix (w : Word) : ℤ :=
  accumulate (fun j => (64 : ℤ) ^ (w j).val) 26

/-- Packed phase counts of both lag differences with two extra constant terms. -/
noncomputable abbrev packed (x : Pair) (h : Time) : ℤ :=
  radix (difference (x false) h) + radix (difference (x true) h) + 2

/-- The packed lag sum vanishes modulo the cyclotomic value. -/
abbrev zeroResidue (x : Pair) (h : Time) := packed x h % modulus64 = 0

/-- Zero-residue conditions for lags one through thirteen. -/
abbrev halfBank (x : Pair) : Prop :=
  ∀ j : Fin 13, zeroResidue x ((j.val + 1 : ℕ) : Time)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
