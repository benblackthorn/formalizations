module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

/-! Define the exponent chart, its flat case and the Fourier chart of F₅². -/

public section

namespace LegendrePairs.Order25.Lines

/-- The field of residues modulo five used for exponents and labels. -/
abbrev F := ZMod 5
/-- A label consists of an outer and an inner coordinate over the field of five elements. -/
abbrev Axis := F × F

/-- Row (s,a) and column (k,t) in the original table. Both component functions store the column
fibre k first. -/
structure Chart where
  /-- The permutation of row labels in each column fibre. -/
  π : F → Equiv.Perm F
  /-- The phase offset with the fibre as first argument and the row label as second. -/
  D : F → F → F

/-- The exponent ak + D(s,k) + tπₖ(s), with the offset stored in fibre-first order. -/
@[expose]
def A (B : Chart) (i j : Axis) : F :=
  i.2*j.1 + B.D j.1 i.1 + j.2*B.π j.1 i.1

/-- The specified row and column maps and additive phases carry chart B to chart C. -/
@[expose]
def Pull (B C : Chart) (R S : Equiv.Perm Axis) (α β : Axis → F) : Prop :=
  ∀ i j, A C i j = A B (R i) (S j) + α i + β j

/-- Chart equivalence by arbitrary site permutations and row and column rephasings. -/
@[expose]
def Ordinary (B C : Chart) : Prop := ∃ R S α β, Pull B C R S α β

/-- Adding v preserves the projective row set, with v normalized to vanish at the origin. -/
@[expose]
def Shift (B : Chart) (v : Axis → F) : Prop :=
  v (0,0) = 0 ∧ ∃ (R : Equiv.Perm Axis) (a : Axis → F),
    ∀ i j, A B (R i) j = A B i j + v j + a i

/-- Every normalized projective row shift is a scalar multiple of the fibre coordinate. -/
@[expose]
def Five (B : Chart) : Prop :=
  ∀ v, Shift B v → ∃ c : F, ∀ j : Axis, v j = c*j.1

/-- Labelled orbit condition. The slope a(k) is nonzero; c(k),d(k)
    are constants in the row label; b(k) is a change of base point
    on the same line. The same r and first-slot pull apply throughout. -/
@[expose]
def Reach (B C : Chart) : Prop :=
  ∃ (r : Equiv.Perm F) (q e : F) (f g a b c d : F → F),
    q ≠ 0 ∧ (∀ k, a k ≠ 0) ∧
    (∀ k s, C.π k s = a k * B.π (q*k+e) (r s) + c k) ∧
    (∀ k s, C.D k s = B.D (q*k+e) (r s) + f s + k*g s +
      b k * B.π (q*k+e) (r s) + d k)

/-- All directions agree up to affine output changes and the offset lies in the gauge space. -/
@[expose]
def Flat (B : Chart) : Prop :=
  ∃ (l : Equiv.Perm F) (f g a b c d : F → F),
    (∀ k, a k ≠ 0) ∧
    (∀ k s, B.π k s = a k * l s + c k) ∧
    (∀ k s, B.D k s = f s + k*g s + b k * l s + d k)

/-- The identity profile and zero offset represent the Fourier matrix of the plane. -/
@[expose]
def Fourier : Chart where
  π := fun _ => Equiv.refl F
  D := fun _ _ => 0

/-- Shared evidence for the field structure in order-five calculations. -/
abbrev primeFiveFact : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

end LegendrePairs.Order25.Lines
