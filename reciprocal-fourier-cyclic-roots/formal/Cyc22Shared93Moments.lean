module

public import Cyc22Shared93Division
public import Cyc22Shared93Trace
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum

public section

open scoped BigOperators

namespace Cyc22.Shared93.Jet

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
variable {q : ℂ}

/-- Factorial reduced to the field of eleven residues. -/
@[expose] def fact (n : ℕ) : Key := (Nat.factorial n : Key)
/-- Power of a residue divided by its factorial normalization. -/
@[expose] def weight (n : ℕ) (i : Key) : Key := i^n / fact n
/-- Factorial-normalized coefficient moment of a shared jet vector. -/
@[expose] def coeff (c : Coeff) (n : ℕ) : Key := mass c (weight n)

theorem fact_ne (n : ℕ) (hn : n < 10) : fact n ≠ 0 := by
  have h : ∀ i : Fin 10, fact i.val ≠ 0 := by decide
  exact h ⟨n,hn⟩

theorem coeff_zero (c : Coeff) : coeff c 0 = aug c := by
  simp [coeff, weight, fact, aug, mass]

theorem coeff_sub (c d : Coeff) (n : ℕ) :
    coeff (c-d) n = coeff c n - coeff d n :=
  mass_sub c d (weight n)

theorem vanished (hq : IsPrimitiveRoot q 22) (c : Coeff) (h : ev q c = 0)
    {n : ℕ} (hn : n < 10) : coeff c n = 0 := by
  have he : c = fun _ => c (Fin.last 10) := funext (flat hq c h)
  rw [he]
  unfold coeff mass weight
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Digit.trace_low n hn, zero_mul, zero_mul]

theorem same (hq : IsPrimitiveRoot q 22) {c d : Coeff} (h : ev q c = ev q d)
    {n : ℕ} (hn : n < 10) : coeff c n = coeff d n := by
  have zero : ev q (c-d) = 0 := by
    unfold ev
    rw [mass_sub]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((coeff_sub c d n).symm.trans (vanished hq _ zero hn))

private theorem cancel (x d : Key) (hd : d ≠ 0) : (x/d)*d = x := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]

private theorem binomial (n : ℕ) (hn : n < 10) (x y : Key) :
    weight n (x+y) =
    ∑ i ∈ Finset.range (n+1), weight i x * weight (n-i) y := by
  apply mul_right_cancel₀ (fact_ne n hn)
  rw [weight, cancel _ _ (fact_ne n hn), add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have sub : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have f : (n.choose i : Key) * fact i * fact (n-i) = fact n := by
    simpa only [fact, Nat.cast_mul] using
      congrArg (fun m : ℕ => (m : Key)) (Nat.choose_mul_factorial_mul_factorial sub)
  calc
    _ = (x^i/fact i * fact i) * (y^(n-i)/fact (n-i) * fact (n-i)) * (n.choose i : Key) := by
      rw [cancel _ _ (fact_ne i (by omega)), cancel _ _ (fact_ne (n-i) (by omega))]
    _ = _ := by
      rw [← f]
      unfold weight
      ring

theorem coeff_times (c d : Coeff) (n : ℕ) (hn : n < 10) :
    coeff (times c d) n =
      ∑ i ∈ Finset.range (n+1), coeff c i * coeff d (n-i) := by
  unfold coeff
  rw [mass_times]
  calc
    _ = ∑ x : Key, ∑ y : Key, ∑ i ∈ Finset.range (n+1),
        (weight i x * (c x : Key)) * (weight (n-i) y * (d y : Key)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [binomial n hn, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ x : Key, ∑ i ∈ Finset.range (n+1), ∑ y : Key,
        (weight i x * (c x : Key)) * (weight (n-i) y * (d y : Key)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      unfold mass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]

end Cyc22.Shared93.Jet
