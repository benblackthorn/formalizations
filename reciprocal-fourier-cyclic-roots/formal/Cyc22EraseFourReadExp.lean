module

public import Cyc22EraseFourDigit

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Transport of all four jet coefficients under a ring map. -/
@[expose] def transport (φ : R →+* S) (x : Digit R) : Digit S :=
  ⟨φ x.k₀,φ x.k₁,φ x.k₂,φ x.k₃⟩

theorem transport_join (φ : R →+* S) (x y : Digit R) :
    transport φ (join x y) = join (transport φ x) (transport φ y) := by
  simp only [transport,join,map_add]

theorem transport_fuse (φ : R →+* S) (x y : Digit R) :
    transport φ (fuse x y) = fuse (transport φ x) (transport φ y) := by
  simp only [transport,fuse,map_add,map_mul]

theorem transport_packet (φ : R →+* S) (m n r : ℕ) (v j l c : Key) (i k h : ℕ) :
    φ (packet (plate (R:=R) m n r v j l c i) (plate m n r v j l c k)
        (plate m n r v j l c h)) =
      packet (plate (R:=S) m n r v j l c i) (plate m n r v j l c k) (plate m n r v j l c h) := by
  simp only [packet,bracket,cubic,plate,atoms,map_sub,map_add,map_mul,map_pow,
    slot_map φ,map_natCast]

theorem transport_digits (φ : R →+* S) (m n r : ℕ) (v j l c : Key) :
    transport φ (digits R m n r v j l c) = digits S m n r v j l c := by
  simp only [transport,digits,limbs,map_add,map_mul,map_ofNat,transport_packet]

theorem transport_deck (φ : R →+* S) (v j l a b d c r s t u : Key) :
    transport φ (deckDigits R v j l a b d c r s t u) = deckDigits S v j l a b d c r s t u := by
  simp only [deckDigits,fourWay,trays,transport_join,transport_fuse,transport_digits]
end

/-- Cubic expression evaluating the jet entries at the given variable. -/
@[expose] def polynomialForm (a : Digit P) := a.k₀ + a.k₁*X + a.k₂*X^2 + a.k₃*X^3

theorem poly_digits (m n r : ℕ) (v j l c : Key) :
    poly (digits ℤ m n r v j l c) = seven X (sheet m n r v j l c) := by
  change polynomialForm (transport (C : ℤ →+* P) (digits ℤ m n r v j l c)) = _
  rw [transport_digits]
  rfl

theorem show_initial (m n r : ℕ) (v j l c : Key) :
    shows (initial m n r v j l c) (digits ℤ m n r v j l c) := by
  unfold shows
  rw [poly_digits]
  exact read_initial m n r v j l c

theorem show_deck (v j l a b d c r s t u : Key) :
    shows (E1 (X:P) 1 ^ 12 * subExp (grain v j l a b d c r s t u))
      (deckDigits ℤ v j l a b d c r s t u) := by
  have pair (x y z : Key) := show_fuse
    (show_initial (left x) (left y) (left z) v j l c)
    (show_initial (right x) (right y) (right z) a b d c)
  have e := show_join (show_join (show_join (pair r s t) (pair r s u)) (pair r t u)) (pair s t u)
  suffices eq :
    E1 (X:P) 1 ^ 12 * subExp (grain v j l a b d c r s t u) =
    (initial (left r) (left s) (left t) v j l c * initial (right r) (right s) (right t) a b d c +
     initial (left r) (left s) (left u) v j l c * initial (right r) (right s) (right u) a b d c +
     initial (left r) (left t) (left u) v j l c * initial (right r) (right t) (right u) a b d c +
     initial (left s) (left t) (left u) v j l c * initial (right s) (right t) (right u) a b d c) by
    rw [eq]
    exact e
  simp only [initial,grain,triples,normFace,map_add,map_mul]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
