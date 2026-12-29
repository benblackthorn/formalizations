module

public import RFT41C14LiteralReadout
public import Mathlib.Data.ZMod.Basic
public import RFT41LogTrim
public import RFT41LogFourier

public section

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength
open CyclicLocalizationFragment.LogChart

/-- Only the exact literal frequency row of the older Labelled.ch is pending here. -/
@[expose] def CentralPower14 (q : ℂ) : Prop :=
  ∀ j i : Key, (central 14 q).row (.inr j) i = q ^ (j * i).val

/-- Assignment with time zero omitted and all inverse variables retained. -/
abbrev Chart14 (R : Type*) := Slots (Rest (0 : Key)) Site R

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Primal chart entries after restoring time zero. -/
@[expose] def chartX14 (u : Chart14 R) : Key → R := X (plug (0 : Key) u)
/-- Time inverse in the reduced physical chart. -/
@[expose] def chartY14 (u : Chart14 R) (i : Key) := u (.inr (.inl i))
/-- Frequency inverse in the reduced physical chart. -/
@[expose] def chartT14 (u : Chart14 R) (j : Key) := u (.inr (.inr j))

end RF.T41.Fourteen.PhysicalLength
