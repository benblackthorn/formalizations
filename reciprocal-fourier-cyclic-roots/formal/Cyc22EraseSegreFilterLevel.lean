module

public import Cyc22EraseSegreFilterParam

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Monomial in the grid entries with the given exponents. -/
@[expose] def word (u : Index → R) (e : Powers) : R := ∏ z, u z ^ e z

omit [Algebra ℂ R] in
theorem word_add (u : Index → R) (e f : Powers) :
    word u (e+f) = word u e * word u f := by
  simp only [word,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

omit [Algebra ℂ R] in
theorem word_spike (u : Index → R) (z : Index) (m : ℕ) :
    word u (spikeExp z m) = u z ^ m := by
  have one (y : Index) : u y ^ spikeExp z m y = if y = z then u y ^ m else 1 := by
    by_cases h : y = z <;> simp [spikeExp,h]
  simp only [word,one]; simp

/-- Sums of monomials of bounded total degree with parameter polynomial coefficients. -/
inductive Level (s : R) (u : Index → R) (n : ℕ) : R → Prop where
  | mono (P : Param) (e : Powers) (bound : weightSum e ≤ n) :
      Level s u n (ev s P * word u e)
  | add {x y : R} : Level s u n x → Level s u n y → Level s u n (x+y)

variable {s x y : R} {u : Index → R} {m n : ℕ}

theorem Level.weak (h : Level s u m x) (le : m ≤ n) : Level s u n x := by
  induction h with
  | mono P e he => exact .mono P e (he.trans le)
  | add _ _ ha hb => exact .add ha hb

theorem Level.coefficient (s : R) (u : Index → R) (P : Param) :
    Level s u 0 (ev s P) := by
  have h : Level s u 0 (ev s P * word u 0) := .mono P 0 (by simp [weightSum])
  simpa [word] using h

theorem Level.scalar (s : R) (u : Index → R) (c : ℂ) :
    Level s u 0 (algebraMap ℂ R c) := by
  have h := Level.coefficient s u (algebraMap ℂ Param c)
  rwa [(ev s).commutes] at h

theorem Level.param (s : R) (u : Index → R) : Level s u 0 s := by
  have h := Level.coefficient s u Polynomial.X
  rwa [show ev s Polynomial.X = s from Polynomial.aeval_X s] at h

theorem Level.power (s : R) (u : Index → R) (z : Index) (m : ℕ) :
    Level s u m (u z ^ m) := by
  have h : Level s u m (ev s 1 * word u (spikeExp z m)) := .mono 1 _ (spike_size z m).le
  rwa [map_one,one_mul,word_spike] at h

theorem Level.slot (s : R) (u : Index → R) (z : Index) :
    Level s u 1 (u z) := by
  simpa only [pow_one] using Level.power s u z 1

theorem Level.mul (hx : Level s u m x) (hy : Level s u n y) :
    Level s u (m+n) (x*y) := by
  induction hx with
  | mono P e he =>
    induction hy with
    | mono Q f hf =>
      have h : Level s u (m+n) (ev s (P*Q) * word u (e+f)) :=
        .mono _ _ (by rw [plus_size]; exact Nat.add_le_add he hf)
      rw [map_mul,word_add,mul_mul_mul_comm] at h
      exact h
    | add _ _ ha hb =>
      rw [mul_add]
      exact .add ha hb
  | add _ _ ha hb =>
    rw [add_mul]
    exact .add ha hb

theorem Level.scale (P : Param) (hx : Level s u n x) : Level s u n (ev s P*x) := by
  simpa only [Nat.zero_add] using (Level.coefficient s u P).mul hx

theorem Level.times (c : ℂ) (hx : Level s u n x) :
    Level s u n (algebraMap ℂ R c*x) := by
  simpa only [Nat.zero_add] using (Level.scalar s u c).mul hx

theorem Level.nil (s : R) (u : Index → R) (n : ℕ) : Level s u n 0 := by
  simpa only [map_zero] using (Level.coefficient s u 0).weak (Nat.zero_le n)

theorem Level.sum {ι : Type} (s : R) (u : Index → R) (n : ℕ) (f : ι → R)
    (hf : ∀ i, Level s u n (f i)) (K : Finset ι) :
    Level s u n (∑ i ∈ K, f i) := by
  induction K using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact .nil _ _ _
  | @insert i K fresh ih =>
    rw [Finset.sum_insert fresh]
    exact (hf i).add ih

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
