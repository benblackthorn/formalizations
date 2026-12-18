module

public import ConductorDescent.Statements.Pairs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.CycleIndexing
import ConductorDescent.Boundary.Roots

/-!
# Transferring a vanishing sum to exponents

A function of exponents modulo the prime power that sums to zero on each
full prime cycle also sums to zero on a vanishing list. This applies to the completed row and to the
two sets of products with their corrections.
-/

public section

namespace ConductorDescent

variable {R : Type*} [AddCommMonoid R] {ζ : ℂ}

/-- A test modulo the prime power that vanishes on each prime cycle
also vanishes on any list whose powers sum to zero. -/
theorem transfer_prime_power {p n : ℕ} (hp : p.Prime)
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) (F : ℕ → R)
    (hmod : ∀ m, F (m % p ^ (n + 1)) = F m)
    (hcycle : ∀ r, r < p ^ n → ∑ j : Fin p, F (r + p ^ n * j.val) = 0)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) (hz : ∑ x, ζ ^ e x = 0) :
    ∑ x, F (e x) = 0 := by
  let E (x : ι) := e x % p ^ (n + 1)
  have he (x : ι) : E x < p ^ (n + 1) := Nat.mod_lt _ (pow_pos hp.pos _)
  have hval (x : ι) : ζ ^ E x = ζ ^ e x := (pow_eq_pow_mod _ hζ.pow_eq_one).symm
  obtain ⟨k, c, f, hc, hf⟩ := prime_power_indexing hp hζ E he
    (by simp_rw [hval]; exact hz)
  have hF (x) : F (e x) = F (E x) := (hmod _).symm
  simp_rw [hF]
  rw [← f.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [hf]
  exact hcycle _ (hc i)

/-- The exponent of a directed product can be taken nonnegative by adding
the alphabet order before subtracting the second exponent. -/
theorem power_difference {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (x y : Fin m) :
    ζ ^ (x.val + m - y.val) = ζ ^ x.val * star (ζ ^ y.val) := by
  have hpos : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt y.isLt)
  have hy : Boundary.IsLetter m (ζ ^ y.val) := Boundary.letter_pow hζ.pow_eq_one
  rw [pow_sub₀ _ (hζ.ne_zero hpos) (by omega), pow_add, hζ.pow_eq_one, mul_one,
    Boundary.star_eq_inv hpos hy]

variable {G : Type*} [Fintype G]

/-- Apply a vanishing-sum rule to the row with one zero exponent appended. -/
theorem transfer_row {W : G → ℂ} (hs : rowSum W = -1) (e : G → ℕ)
    (he : ∀ x, W x = ζ ^ e x) (F : ℕ → R)
    (rule : ∀ E : Option G → ℕ, (∑ x, ζ ^ E x) = 0 → (∑ x, F (E x)) = 0) :
    F 0 + ∑ x, F (e x) = 0 := by
  have hz : ∑ x : Option G, ζ ^ x.elim 0 e = 0 := by
    rw [Fintype.sum_option]
    change ζ ^ 0 + ∑ x, ζ ^ e x = 0
    simp_rw [← he]
    change ζ ^ 0 + rowSum W = 0
    rw [hs, pow_zero, add_neg_cancel]
  have h := rule (fun x => x.elim 0 e) hz
  rw [Fintype.sum_option] at h
  exact h

/-- Apply a vanishing-sum rule to the two lists of right differences with
one zero exponent appended to each. -/
theorem transfer_lag [Group G] {m : ℕ} (hζ : IsPrimitiveRoot ζ m)
    {A B : G → ℂ} (e f : G → Fin m) (he : ∀ x, A x = ζ ^ (e x).val)
    (hf : ∀ x, B x = ζ ^ (f x).val) {t : G} (ht : autocorrelation A t + autocorrelation B t = -2)
    (F : ℕ → R)
    (rule : ∀ E : Option G ⊕ Option G → ℕ, (∑ x, ζ ^ E x) = 0 → (∑ x, F (E x)) = 0) :
    (F 0 + ∑ x, F ((e x).val + m - (e (x * t)).val)) +
      (F 0 + ∑ x, F ((f x).val + m - (f (x * t)).val)) = 0 := by
  let dif (v : G → Fin m) (x : Option G) :=
    x.elim 0 (fun i => (v i).val + m - (v (i * t)).val)
  let E : Option G ⊕ Option G → ℕ := Sum.elim (dif e) (dif f)
  have hz : ∑ x, ζ ^ E x = 0 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_option, E, Sum.elim_inl, Sum.elim_inr,
      dif, Option.elim_none, Option.elim_some, pow_zero, power_difference hζ]
    simp_rw [← he, ← hf]
    change 1 + autocorrelation A t + (1 + autocorrelation B t) = 0
    rw [add_add_add_comm, ht, one_add_one_eq_two, add_neg_cancel]
  have h := rule E hz
  simp only [Fintype.sum_sum_type, Fintype.sum_option] at h
  exact h

end ConductorDescent
