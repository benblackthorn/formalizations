module

public import ConductorDescent.Applications.ShiftPrincipal
import ConductorDescent.Applications.PrimePowerCounts
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.VanishingLists
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The inventory change at a prime-order shift

At each nonidentity lag the corrected multiplicities of one and the basic
prime-order root agree. Removing the two corrections gives an excess of
negative two, independent of the lag.
-/

public section

namespace ConductorDescent

private noncomputable def excess (ω z : ℂ) : ℤ :=
  (if z = 1 then 1 else 0) - (if z = ω then 1 else 0)

variable {p n : ℕ} {ζ : ℂ}

private theorem excess_zero {ι : Type*} [Fintype ι] (hp : p.Prime)
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) {W : ι → ℂ} (hw : IsRow (p ^ (n + 1)) W)
    (hs : ∑ x, W x = 0) : ∑ x, excess (ζ ^ (p ^ n)) (W x) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e, he⟩ := row_exponents hζ hw
  simp_rw [he] at hs
  have hc := prime_power_fibre_card hp hζ (fun x => (e x).val) (fun x => (e x).isLt)
    hs (r := 0) (j := 1) (pow_pos hp.pos _) hp.one_lt
  simp only [Nat.mul_one, Nat.zero_add, Fintype.card_subtype] at hc
  have hx {r : ℕ} (hr : r < p ^ (n + 1)) (x : ι) : W x = ζ ^ r ↔ (e x).val = r := by
    rw [he]
    exact ⟨hζ.pow_inj (e x).isLt hr, fun h => by rw [h]⟩
  have h₁ (x : ι) : W x = 1 ↔ (e x).val = 0 := by
    simpa only [pow_zero] using hx (pow_pos hp.pos _) x
  have h₂ := hx (show p ^ n < p ^ (n + 1) from pow_lt_pow_right₀ hp.one_lt (by omega))
  simp only [excess, h₁, h₂, Finset.sum_sub_distrib, Finset.sum_boole, hc, sub_self]

private theorem product_excess {k : ℕ} [NeZero k] (hζ : IsPrimitiveRoot ζ k)
    (x y d : ZMod k) :
    excess (ζ ^ d.val) (ζ ^ x.val * star (ζ ^ y.val)) =
      (if x = y then 1 else 0) - (if x = y + d then 1 else 0) := by
  have hy : ζ ^ y.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))
  have hn : ‖ζ ^ y.val‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (NeZero.ne _), one_pow]
  have h₀ : ζ ^ x.val / ζ ^ y.val = 1 ↔ x = y := by
    rw [div_eq_iff hy, one_mul]
    exact (digit_power_injective hζ).eq_iff
  have h₁ : ζ ^ x.val / ζ ^ y.val = ζ ^ d.val ↔ x = y + d := by
    rw [div_eq_iff hy, mul_comm, ← digit_power_add hζ]
    exact (digit_power_injective hζ).eq_iff
  rw [Complex.star_def, ← Complex.inv_eq_conj hn, ← div_eq_mul_inv, excess]
  simp only [h₀, h₁]

/-- The pooled excess of digit zero over the prime-order digit is negative two
at every nonidentity lag. The input pair need not be normalized. -/
theorem lag_excess_at_prime {G : Type*} [Group G] [Fintype G] [NeZero p] (hp : p.Prime)
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) {A B : G → ℂ}
    (h : (A, B) ∈ legendrePairs (p ^ (n + 1)) G)
    (e f : G → ZMod (p ^ (n + 1))) (he : ∀ x, A x = ζ ^ (e x).val)
    (hf : ∀ x, B x = ζ ^ (f x).val) {t : G} (ht : t ≠ 1) :
    lagExcess e (p ^ n : ℕ) t + lagExcess f (p ^ n : ℕ) t = -2 := by
  have hz := excess_zero hp hζ (corrected_alphabet h t) (corrected_sum h ht)
  have hω : IsPrimitiveRoot (ζ ^ (p ^ n)) p := hζ.pow (pow_pos hp.pos _) (pow_succ _ _)
  have h₁ : excess (ζ ^ (p ^ n)) 1 = 1 := by simp [excess, Ne.symm (hω.ne_one hp.one_lt)]
  have hd : ((p ^ n : ℕ) : ZMod (p ^ (n + 1))).val = p ^ n :=
    ZMod.val_natCast_of_lt (pow_lt_pow_right₀ hp.one_lt (by omega))
  simp only [Fintype.sum_sum_type, Fintype.sum_option, correctedList, completedRow,
    Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, h₁, he, hf] at hz
  rw [add_add_add_comm, one_add_one_eq_two] at hz
  have hm (x y : ZMod (p ^ (n + 1))) := product_excess hζ x y (p ^ n : ℕ)
  simp only [hd] at hm
  simp_rw [hm] at hz
  exact eq_neg_of_add_eq_zero_right hz

end ConductorDescent
