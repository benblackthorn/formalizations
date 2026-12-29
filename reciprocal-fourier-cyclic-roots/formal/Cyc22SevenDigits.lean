module

/-!
# Occupancy elimination on the nine individual indicator variables

The variables are in the order 0,2,−2,3,−3,4,−4,5,−5.
All constraints are linear integer arithmetic and fixed moduli.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

/-- Occupancies at the nine surviving normalized residues. -/
structure Digits where
  /-- Occupancy at normalized residue zero in the nine-site pattern. -/
  z : Nat
  /-- Occupancy at normalized residue two in the nine-site pattern. -/
  a : Nat
  /-- Occupancy at normalized residue negative two in the nine-site pattern. -/
  b : Nat
  /-- Occupancy at normalized residue three in the nine-site pattern. -/
  c : Nat
  /-- Occupancy at normalized residue negative three in the nine-site pattern. -/
  d : Nat
  /-- Occupancy at normalized residue four in the nine-site pattern. -/
  e : Nat
  /-- Occupancy at normalized residue negative four in the nine-site pattern. -/
  f : Nat
  /-- Occupancy at normalized residue five in the nine-site pattern. -/
  g : Nat
  /-- Occupancy at normalized residue negative five in the nine-site pattern. -/
  h : Nat
deriving DecidableEq

/-- Each occupancy belongs to {0,1}. -/
@[expose] def Digits.small (D : Digits) : Prop :=
  D.z ≤ 1 ∧ D.a ≤ 1 ∧ D.b ≤ 1 ∧ D.c ≤ 1 ∧ D.d ≤ 1 ∧
    D.e ≤ 1 ∧ D.f ≤ 1 ∧ D.g ≤ 1 ∧ D.h ≤ 1

/-- Count occupied sites. -/
@[expose] def Digits.size (D : Digits) : Nat :=
  D.z + (D.a + D.b) + (D.c + D.d) + (D.e + D.f) + (D.g + D.h)

/-- Least residues of the squares: 4,9,5,3. -/
@[expose] def Digits.squares (D : Digits) : Nat :=
  4*(D.a + D.b) + 9*(D.c + D.d) + 5*(D.e + D.f) + 3*(D.g + D.h)

/-- Positive terms in the signed cubic sum. -/
@[expose] def Digits.up (D : Digits) : Nat := 6*D.a + 2*D.c + 5*D.e + D.h

/-- Negative terms in the signed cubic sum. -/
@[expose] def Digits.down (D : Digits) : Nat := 6*D.b + 2*D.d + 5*D.f + D.g

/-- Both modular equations, with the prescribed sizes. -/
@[expose] def Digits.pass (D : Digits) : Prop :=
  (D.size = 3 ∨ D.size = 4) ∧ D.squares % 11 = D.size ∧ D.up % 11 = D.down % 11

/-- E₊ = {2,4,5,−5}. -/
@[expose] def posDigits : Digits := ⟨0,1,0,0,0,1,0,1,1⟩

/-- E₋ = {−2,−4,5,−5}. -/
@[expose] def negDigits : Digits := ⟨0,0,1,0,0,0,1,1,1⟩

/-- Symmetric E = {2,−2,3,−3}. -/
@[expose] def symDigits : Digits := ⟨0,1,1,1,1,0,0,0,0⟩

private instance (D : Digits) : Decidable D.pass := by
  unfold Digits.pass
  infer_instance

/-- The nine binary coordinates give 512 possible records. -/
private theorem binary_table :
    ∀ z a b c d e f g h : Fin 2,
      let D := Digits.mk z a b c d e f g h
      D.pass ↔ D = posDigits ∨ D = negDigits ∨ D = symDigits := by
  decide +kernel

/-- Necessary and sufficient indicator patterns; no selected set is an input. -/
theorem digits_iff (D : Digits) (hs : D.small) :
    D.pass ↔ D = posDigits ∨ D = negDigits ∨ D = symDigits := by
  obtain ⟨z,a,b,c,d,e,f,g,h⟩ := D
  obtain ⟨hz,ha,hb,hc,hd,he,hf,hg,hh⟩ := hs
  exact binary_table
    ⟨z,Nat.lt_succ_of_le hz⟩ ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩ ⟨e,Nat.lt_succ_of_le he⟩
    ⟨f,Nat.lt_succ_of_le hf⟩ ⟨g,Nat.lt_succ_of_le hg⟩ ⟨h,Nat.lt_succ_of_le hh⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
