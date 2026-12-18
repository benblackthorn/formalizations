module

public import ConductorDescent.Applications.TwinTrials

/-!
# Recovering the weighted entries

The value of an unknown at a free site is one of zero,
one and two. Base-three assignments therefore suffice to
reconstruct every admissible solution.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

variable {w p d a n m : ℕ} {M : ℕ → Lanes} {x : Word}

theorem all_trits (hp : p < w) (z : Word) (d : ℕ) :
    ∃ o < 3 ^ d, ∀ i < d, coeff w p o (trit w d i) = ((z i).val % 3 : ℕ) := by
  induction d with
  | zero => exact ⟨0, by decide, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ d ih =>
    obtain ⟨o, ho, he⟩ := ih
    let k := (z d).val % 3
    have hk : k < 3 := Nat.mod_lt _ (by decide)
    refine ⟨k * 3 ^ d + o, ?_, fun i hi => ?_⟩
    · rw [pow_succ]
      exact field_bound ho hk
    rw [grid, trit]
    by_cases h : i = d
    · subst i
      rw [ite_eq_left rfl, coeff_collect (field_bound hp ho) hk, at_uniform (field_bound hp ho)]
    rw [ite_eq_right h, coeff_broadcast (field_bound hp ho) hk, ← coeff, he _ (by omega)]

private theorem parameters (h : Satisfies w p n m M x) (hp : p < w)
    (hd : free w p (pivot w n m M) n ≤ d) (hx : ∀ i < n, (x i).val < 3) :
    ∃ o < 3 ^ d, ∀ i < n, score w p d (basis w n m d M i)
      (fun j => coeff w p o (trit w d j)) = x i := by
  let P := pivot w n m M
  obtain ⟨z, hz⟩ := assign w p n P x
  obtain ⟨o, ho, ht⟩ := all_trits hp z d
  let y := fun j => coeff w p o (trit w d j)
  have ha : Assigned w p n P x y := by
    intro j hj hz'
    have hj' : free w p P j < d := lt_of_lt_of_le (free_lt hj hz') hd
    rw [show y (free w p P j) = _ from ht _ hj', hz _ hj hz',
      Nat.mod_eq_of_lt (hx _ hj), ZMod.natCast_zmod_val]
  refine ⟨o, ho, fun i hi => ?_⟩
  exact (back_score h hp hd ha le_rfl i hi).trans (ite_eq_right (by omega))

theorem reconstruct (h : Satisfies w p 29 43 (matrix a w) x) (hp : p < w)
    (hv : valid a w d = true) (hx : ∀ i < 29, (x i).val < 3) :
    ∃ o < 3 ^ d, ∀ i < 29, coeff w p o (values a w d i) = x i := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
  have he := mask_bit hp
  rw [← hv.2] at he
  obtain ⟨o, ho, ht⟩ := parameters h hp ((tally_bit hp).mp he).le hx
  refine ⟨o, ho, fun i hi => ?_⟩
  rw [values, OddCatalog.small_eq, coeff, at_total, ← ht i hi, score]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [at_times, ← coeff, coeff_broadcast hp ho, at_get]
  rfl

end ConductorDescent.Twin
