module

public import ConductorDescent.Applications.LabelBlocks
import ConductorDescent.Applications.WeightedSums
import ConductorDescent.Boundary.Roots
import Mathlib.Algebra.Field.ZMod

/-!
# Nonvanishing for the original complex coefficients

A proper block has fewer than twenty-nine sites. Twisting each
letter by a nonprincipal character of time gives roots of order
dividing 29k. The vanishing-sum lemma with weight exponent k
separates every term when k is prime to twenty-nine.
-/

public section

namespace ConductorDescent

open BinaryOverlap

/-- A Fourier coefficient on a prescribed subset of sites. -/
@[expose]
noncomputable def partialSpectrum (A : CyclicTime 29 → ℂ) (S : Finset (ZMod 29))
    (ω : ℂ) (j : ZMod 29) : ℂ :=
  ∑ x ∈ S, A (Multiplicative.ofAdd x) * χ ω (j * x)

variable {A : CyclicTime 29 → ℂ} {S : Finset (ZMod 29)} {k : ℕ} {ω : ℂ} {j : ZMod 29}

theorem partialSpectrum_ne_zero (hω : IsPrimitiveRoot ω 29) (hj : j ≠ 0)
    (ha : IsRow k A) (hk : ¬ 29 ∣ k) (hp : S.Nonempty) (hl : S.card < 29) :
    partialSpectrum A S ω j ≠ 0 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hn : 0 < k := Nat.pos_of_ne_zero fun h => hk (h ▸ dvd_zero 29)
  let W (x : S) := A (Multiplicative.ofAdd x.val) * χ ω (j * x.val)
  have hu (x : S) : W x ^ k = χ ω ((k : ZMod 29) * (j * x.val)) := by
    unfold W
    rw [char_smul hω, mul_pow, show A _ ^ k = 1 from ha _, one_mul]
  have hw : IsRow (k * 29) W := by
    intro x
    change W x ^ (k * 29) = 1
    rw [pow_mul, hu, χ, pow_right_comm, hω.pow_eq_one, one_pow]
  have hi (x y : S) (h : W x ^ k = W y ^ k) : x = y := by
    rw [hu, hu] at h
    have hne : (k : ZMod 29) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hk
    exact Subtype.ext (mul_left_cancel₀ hj (mul_left_cancel₀ hne
      (ZMod.val_injective 29 (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))))
  intro hz
  rw [partialSpectrum, ← Finset.sum_coe_sort] at hz
  obtain ⟨a, ha⟩ := hp
  let t : S := ⟨a, ha⟩
  have hq : ∀ p : ℕ, p.Prime → p ∣ k * 29 → p ≤ 28 → p ∣ k := by
    intro p h hp hl
    rcases h.dvd_mul.mp hp with h₁ | h₂
    · exact h₁
    have hh := (Nat.dvd_prime (by decide : Nat.Prime 29)).mp h₂
    have := h.ne_one
    omega
  have hc : Fintype.card S ≤ 28 := by rw [Fintype.card_coe]; omega
  have he := weighted_occurrences (Nat.mul_pos hn (by decide)) hn hq hw hz hc
    (fun x => if x = t then 1 else 0) (fun x y h => by rw [hi x y h])
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq'] at he
  exact Boundary.letter_ne_zero (Nat.mul_pos hn (by decide)).ne' (hw t) he

end ConductorDescent
