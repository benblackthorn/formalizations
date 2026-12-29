module

public import BHT11DirectSpike

public section

noncomputable section
namespace BHT11Direct
open scoped ComplexConjugate

variable {q p r : ℕ} {ζ η : ℂ}

/-- Only the scalar q-root identities used below; no relation on an array. -/
structure RootLaw (q : ℕ) (ζ : ℂ) : Prop where
  /-- The character at residue zero is one. -/
  at_zero : phase ζ (0 : ZMod q) = 1
  /-- Adding exponents multiplies the character values. -/
  plus : ∀ x y : ZMod q, phase ζ (x+y) = phase ζ x * phase ζ y
  /-- The generating root has absolute value one. -/
  unit : ζ * conj ζ = 1

theorem RootLaw.power (law : RootLaw q ζ) (t : ZMod q) (n : ℕ) :
    phase ζ t ^ n = phase ζ ((n : ZMod q)*t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, law.at_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, law.plus]

theorem RootLaw.minus (law : RootLaw q ζ) (t v : ZMod q) :
    phase ζ (t-v) = phase ζ t * conj (phase ζ v) := by
  have norm : phase ζ v * conj (phase ζ v) = 1 := by
    unfold phase
    rw [map_pow, ← mul_pow, law.unit, one_pow]
  calc
    _ = phase ζ (t-v) * (phase ζ v * conj (phase ζ v)) := by rw [norm, mul_one]
    _ = _ := by rw [← mul_assoc, ← law.plus, sub_add_cancel]

/-- Coefficient of a velocity difference in a row equation after taking entrywise powers. -/
@[expose] def weight (ζ η : ℂ) (n : ℕ) (s z s' z' : ZMod q) (h h' : Word p r)
    (k y : ZMod q) (x : Word p r) : ℂ :=
  H q p r ζ η ((s,z),h) ((k,y),x) ^ n *
    conj (H q p r ζ η ((s',z'),h') ((k,y),x) ^ n)

theorem read_weight (law : RootLaw q ζ) (η : ℂ)
    (u : (ZMod q)ˣ) (n : ℕ) (hn : (n : ZMod q) = (u : ZMod q))
    (s z s' z' : ZMod q) (h h' : Word p r) (k y : ZMod q) (x : Word p r) :
    weight ζ η n s z s' z' h h' k y x =
      phase ζ (base u s z s' z' k y) *
        (phase η (dot h x)^n * conj (phase η (dot h' x)^n)) := by
  simp only [weight, H, Matrix.of_apply, mul_pow, map_mul, law.power, hn, base, law.minus]
  ring

end BHT11Direct
