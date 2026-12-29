module

public import RFT31IncidenceStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

variable {m : ℕ}

/-- Unit vector for a present label and zero for the anchor. -/
abbrev flag (a : Option (Fin m)) (j : Fin m) : ℤ := if a = some j then 1 else 0

/-- Difference of two label vectors. -/
abbrev arrow (a b : Option (Fin m)) : Fin m → ℤ := flag a - flag b

/-- A vector represented by an ordered pair of labels. -/
@[expose] def directed (v : Fin m → ℤ) : Prop :=
  ∃ a b : Option (Fin m), v = arrow a b

/-- A sum of two directed label differences. -/
@[expose] def mixed (v : Fin m → ℤ) : Prop :=
  ∃ p q : Fin m → ℤ, directed p ∧ directed q ∧ v = p + q

/-- Integer pairing of a row with the height vector. -/
abbrev probe (v b : Fin m → ℤ) : ℤ := ∑ j, v j * b j

/-- Laurent monomial with the prescribed integer exponents. -/
noncomputable abbrev monomial (y : Fin m → ℂˣ) (v : Fin m → ℤ) : ℂˣ :=
  ∏ j, y j ^ (v j)

/-- Only the zero height vector pairs to zero with every row. -/
@[expose] def separates {ι : Type} (R : ι → Fin m → ℤ) : Prop :=
  ∀ b : Fin m → ℤ, (∀ i, probe (R i) b = 0) → ∀ j, b j = 0

/-- A chart is only an enumeration: none is the actual origin. -/
structure Frame (n : ℕ) [NeZero n] where
  /-- Bijection assigning one position to the anchor and labels to the rest. -/
  entry : ZMod n ≃ Option (Fin (n - 1))
  atZero : entry 0 = none

variable {n : ℕ} [NeZero n] {x v : ZMod n → ℂ} {d : ℕ}

/-- Shifted label of a variable occurrence, with constants at the anchor. -/
abbrev source (F : Frame n) (h : ZMod n) (d : ℕ) :
    Occ n d → Option (Fin (n - 1)) :=
  Sum.elim (fun j => F.entry (j + h)) (fun _ => none)

/-- Unshifted label of a variable occurrence, with constants at the anchor. -/
abbrev target (F : Frame n) (d : ℕ) : Occ n d → Option (Fin (n - 1)) :=
  Sum.elim (fun j => F.entry j) (fun _ => none)

/-- Exponent difference attached to one occurrence in a lag equation. -/
abbrev slot (F : Frame n) (h : ZMod n) (d : ℕ) (i : Occ n d) :=
  arrow (source F h d i) (target F d i)

/-- Difference of the two occurrence vectors in a constraint. -/
abbrev row (F : Frame n) (r : Constraint x v d) : Fin (n - 1) → ℤ :=
  slot F r.h d r.i - slot F r.h d r.j

/-- Extension of the height function by zero at the anchor. -/
abbrev fullHeight (F : Frame n) (b : Fin (n - 1) → ℤ) (j : ZMod n) : ℤ :=
  (F.entry j).elim 0 b

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
