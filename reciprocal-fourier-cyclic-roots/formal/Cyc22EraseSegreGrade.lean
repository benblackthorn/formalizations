module

public import Cyc22EraseSegreSingle

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

/-- Natural exponent vectors on pairs of grid indices. -/
abbrev Powers := Index → ℕ

/-- Total degree of a grid exponent vector. -/
@[expose] def weightSum (e : Powers) : ℕ := ∑ z, e z

/-- Product of the time and reciprocal coordinates raised to the prescribed powers. -/
@[expose] def factorWord (q : ℂ) (e : Powers) : Critical q central :=
  ∏ z, Z q z ^ e z

/-- Exponent vector concentrated at one grid pair. -/
@[expose] def spikeExp (z : Index) (m : ℕ) : Powers := fun y => if y = z then m else 0

theorem spike_size (z : Index) (m : ℕ) :
    weightSum (spikeExp z m) = m := by simp [weightSum,spikeExp]

theorem spike_word (q : ℂ) (z : Index) (m : ℕ) :
    factorWord q (spikeExp z m) = Z q z ^ m := by
  have one (y : Index) : Z q y ^ spikeExp z m y = if y = z then Z q z ^ m else 1 := by
    by_cases h : y = z <;> simp [spikeExp,h]
  simp only [factorWord,one]; simp

theorem plus_size (e f : Powers) :
    weightSum (e+f) = weightSum e + weightSum f := by
  simp only [weightSum,Pi.add_apply,Finset.sum_add_distrib]

theorem plus_word (q : ℂ) (e f : Powers) :
    factorWord q (e+f) = factorWord q e * factorWord q f := by
  simp only [factorWord,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

/-- The degree filtration inside the fixed, possibly nonreduced central quotient. -/
inductive Degree (q : ℂ) (n : ℕ) : Critical q central → Prop where
  | mono (c : ℂ) (e : Powers) (bound : weightSum e ≤ n) :
      Degree q n (algebraMap ℂ (Critical q central) c * factorWord q e)
  | add {x y : Critical q central} :
      Degree q n x → Degree q n y → Degree q n (x+y)

variable {q : ℂ} {m n : ℕ} {x y : Critical q central}

theorem Degree.weak (h : Degree q m x) (le : m ≤ n) : Degree q n x := by
  induction h with
  | mono c e he => exact .mono c e (he.trans le)
  | add _ _ ha hb => exact .add ha hb

theorem Degree.scalar (q : ℂ) (c : ℂ) :
    Degree q 0 (algebraMap ℂ (Critical q central) c) := by
  have h : Degree q 0 (algebraMap ℂ (Critical q central) c * factorWord q 0) :=
    .mono c 0 (by simp [weightSum])
  simpa [factorWord] using h

theorem letter_power (q : ℂ) (z : Index) (k : ℕ) :
    Degree q k (Z q z ^ k) := by
  have h : Degree q k
      (algebraMap ℂ (Critical q central) 1 * factorWord q (spikeExp z k)) :=
    .mono 1 _ (spike_size z k).le
  rwa [map_one,one_mul,spike_word] at h

theorem letter (q : ℂ) (z : Index) : Degree q 1 (Z q z) := by
  simpa only [pow_one] using letter_power q z 1

theorem Degree.mul (hx : Degree q m x) (hy : Degree q n y) :
    Degree q (m+n) (x*y) := by
  induction hx with
  | mono c e he =>
    induction hy with
    | mono b f hf =>
      have h : Degree q (m+n)
          (algebraMap ℂ (Critical q central) (c*b) * factorWord q (e+f)) :=
        .mono _ _ (by rw [plus_size]; exact Nat.add_le_add he hf)
      rw [map_mul,plus_word,mul_mul_mul_comm] at h
      exact h
    | add _ _ ha hb =>
      rw [mul_add]
      exact .add ha hb
  | add _ _ ha hb =>
    rw [add_mul]
    exact .add ha hb

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
