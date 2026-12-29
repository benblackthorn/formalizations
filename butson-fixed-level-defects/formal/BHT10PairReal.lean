module

public import BHT10PairOrbits
public import Mathlib.Analysis.Complex.Basic

public section

/- Real arrays encoded on the exact T-cycles. No choice of an orientation
   for exchanged cycles, no factor of two on a preserved cycle. -/
noncomputable section
open scoped ComplexConjugate

namespace BHT10.Physical

variable {K : Type*} [Field K]

private theorem conj_scalar (a : ℝ) (z : ℂ) : conj (a • z) = a • conj z := by
  apply Complex.ext
  · simp only [Complex.conj_re, Complex.smul_re]
  · simp only [Complex.conj_im, Complex.smul_im, smul_eq_mul, mul_neg]

/-- Both reflections must send the array value to its complex conjugate. -/
@[expose] def rule (w : K × K → ℂ) : Prop :=
  ∀ x, w (R x) = conj (w x) ∧ w (S x) = conj (w x)

/-- Real vector space of complex arrays satisfying the two reflection rules. -/
@[expose] def mixed (K : Type*) [Field K] : Submodule ℝ (K × K → ℂ) where
  carrier := {w | rule w}
  zero_mem' := by
    intro x
    simp
  add_mem' := by
    intro w z hw hz x
    have f : rule w := hw
    have g : rule z := hz
    simp only [Pi.add_apply, (f x).1, (f x).2, (g x).1, (g x).2, map_add,
      and_self]
  smul_mem' := by
    intro a w hw x
    have f : rule w := hw
    simp only [Pi.smul_apply, (f x).1, (f x).2, conj_scalar, and_self]

theorem obeys (w : mixed K) : rule w.val := w.property

theorem constant_step (w : mixed K) (x : K × K) : w.val (T x) = w.val x := by
  rw [T, (obeys w (R x)).2, (obeys w x).1]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im, neg_neg]

/-- Real half-sum and imaginary half-difference of the labels on two mirror cycles. -/
def value (a : Cycles K → ℝ) (c : Cycles K) : ℂ :=
  ⟨(a c + a (mirror c)) / 2, (a c - a (mirror c)) / 2⟩

theorem flip_value (a : Cycles K → ℝ) (c : Cycles K) :
    value a (mirror c) = conj (value a c) := by
  apply Complex.ext <;>
    simp only [Complex.conj_re, Complex.conj_im, value, mirror_twice] <;> ring

/-- Construct an array satisfying both reflection rules from a real label on each cycle. -/
def realize (a : Cycles K → ℝ) : mixed K :=
  ⟨fun x => value a (orbitOf x), by
    intro x
    change value a (orbitOf (R x)) = conj (value a (orbitOf x)) ∧
      value a (orbitOf (S x)) = conj (value a (orbitOf x))
    rw [← mirror_at, second_at]
    exact ⟨flip_value a _, flip_value a _⟩⟩

/-- Read a real cycle coordinate by adding the real and imaginary parts of the array value. -/
def sample (w : mixed K) : Cycles K → ℝ :=
  Quot.lift (fun x => (w.val x).re + (w.val x).im) (by
    intro x y h
    change T x = y at h
    subst y
    rw [constant_step])

theorem sample_at (w : mixed K) (x : K × K) :
    sample w (orbitOf x) = (w.val x).re + (w.val x).im := by rfl

/-- Linear parametrization of the mixed array by one real number per cycle. -/
def chart (K : Type*) [Field K] : (Cycles K → ℝ) ≃ₗ[ℝ] mixed K where
  toFun := realize
  invFun := sample
  left_inv a := by
    funext c
    refine Quot.inductionOn c ?_
    intro x
    change (value a (orbitOf x)).re + (value a (orbitOf x)).im = a (orbitOf x)
    simp only [value]
    ring
  right_inv w := by
    apply Subtype.ext
    funext x
    change value (sample w) (orbitOf x) = w.val x
    apply Complex.ext <;>
      simp only [value, mirror_at, sample_at, (obeys w x).1, Complex.conj_re,
        Complex.conj_im] <;> ring
  map_add' a b := by
    apply Subtype.ext
    funext x
    change value (a + b) (orbitOf x) = value a (orbitOf x) + value b (orbitOf x)
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, value, Pi.add_apply] <;> ring
  map_smul' t a := by
    apply Subtype.ext
    funext x
    change value (t • a) (orbitOf x) = t • value a (orbitOf x)
    apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, value, Pi.smul_apply,
        smul_eq_mul] <;> ring

end BHT10.Physical
