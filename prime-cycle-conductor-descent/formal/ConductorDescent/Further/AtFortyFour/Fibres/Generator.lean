module

public import ConductorDescent.Further.AtFortyFour.Fibres.Affine
import ConductorDescent.Further.AtFortyFour.Fibres.Single

/-!
# Reversing the exponent labels

Changing the chosen generator preserves the two rows exactly.
-/

public section

namespace ConductorDescent.FortyFour

variable {q : ℕ} {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}

/-- Negate an exponent modulo `q` and return its least nonnegative representative. -/
@[expose]
def invertLetter (e : Fin q) : Fin q :=
  ⟨(q-e.val)%q, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := e.isLt; omega))⟩

theorem reverse_pow {ζ : ℂ} (h : IsPrimitiveRoot ζ q) (e : Fin q) :
    ζ⁻¹ ^ (invertLetter e).val = ζ ^ e.val := by
  have ne : ζ ≠ 0 := h.ne_zero (by have := e.isLt; omega)
  unfold invertLetter
  rw [← pow_eq_pow_mod _ h.inv.pow_eq_one, inv_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, Nat.sub_add_cancel e.isLt.le,
    h.pow_eq_one])

theorem reverse_digit (e : Fin (3^(n+2))) :
    ((invertLetter e).val : ZMod 3) = -(e.val : ZMod 3) := by
  have dv : 3 ∣ 3^(n+2) := dvd_pow_self _ (by omega)
  have h := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr
    (Nat.mod_mod_of_dvd (3^(n+2)-e.val) dv)
  unfold invertLetter
  rw [h, Nat.cast_sub e.isLt.le, (ZMod.natCast_eq_zero_iff _ _).mpr dv, zero_sub]

theorem reverse_dvd (e : Fin (3^(n+2))) :
    3 ∣ (invertLetter e).val ↔ 3 ∣ e.val := by
  rw [← ZMod.natCast_eq_zero_iff, reverse_digit, neg_eq_zero, ZMod.natCast_eq_zero_iff]

/-- Use the inverse primitive root and negate all exponents, interchanging the two ternary
masks. -/
@[expose]
noncomputable def Higher.invert (H : Higher 3 n G) : Higher 3 n G where
  prime := H.prime
  small := H.small
  size := H.size
  root := H.root⁻¹
  primitive := H.primitive.inv
  low := invertLetter ∘ H.low
  high := invertLetter ∘ H.high
  lower x := (reverse_dvd _).mpr (H.lower x)
  moving := by
    obtain ⟨x,h⟩ := H.moving
    exact ⟨x,mt (reverse_dvd _).mp h⟩
  pair := by
    have flip (A : G → Fin (3^(n+2))) :
        powerRow H.root⁻¹ (invertLetter ∘ A) = powerRow H.root A :=
      funext fun x => reverse_pow H.primitive (A x)
    rw [flip, flip]
    exact H.pair

theorem invert_code (H : Higher 3 n G) (f : Chart k G) (c : I) (j : J) :
    (code H.invert f c j : ZMod 3) = -(code H f c j : ZMod 3) := reverse_digit _

/-- Each nonzero ternary digit labels exactly one fibre, with distinct fibres for the two
digits. -/
abbrev SingleTags (u : Tags) :=
  ∃ r s, r ≠ s ∧ (∀ c, u c = 1 ↔ c = r) ∧ (∀ c, u c = 2 ↔ c = s)

theorem no_single {H : Higher 3 n G} {f : Chart k G} {u : Tags} {z : Route}
    (h : ∀ c j, (code H f c j : ZMod 3) = digits u z c j) : ¬SingleTags u := by
  rintro ⟨r,s,ne,a,b⟩
  have mask (c) (x : ZMod 3) (hx : x ≠ 0) :
      (∃ i, (code H f c i : ZMod 3) = x) ↔ u c = x := by
    constructor
    · rintro ⟨i,hi⟩
      rw [h, digits] at hi
      split at hi
      · exact hi
      exact (hx hi.symm).elim
    intro e
    exact ⟨offset (z c), by rw [h, digits, sub_self, ite_eq_left (by decide), e]⟩
  refine single_impossible H f r s ne (fun c => ?_)
    (fun c => (mask c 1 (by decide)).trans (a c))
    (fun c => (mask c 2 (by decide)).trans (b c))
  exact ⟨2 + offset (z c), by rw [h, digits, add_sub_cancel_right,
    ite_eq_right (by decide)]⟩

end ConductorDescent.FortyFour
