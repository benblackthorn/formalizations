module

public import RFT31MinorUnit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open Matrix

variable {m : ℕ} {ι : Type} {R : ι → Fin m → ℤ}

/-- Expand only the marked rows. Every unmarked row is already directed. -/
theorem stage_bound (s : Finset (Fin m)) (A : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i ∈ s, mixed (A i)) (ht : ∀ i, i ∉ s → directed (A i)) :
    |A.det| ≤ 2 ^ s.card := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rw [Finset.card_empty, pow_zero]
    exact directed_bound A fun i => ht i (Finset.notMem_empty _)
  | insert i s hi ih =>
    obtain ⟨u, v, hu, hv, he⟩ := hs i (Finset.mem_insert_self i s)
    have hr (w : Fin m → ℤ) (hw : directed w) :
        |(A.updateRow i w).det| ≤ 2 ^ s.card := by
      apply ih
      · intro j hj
        have hn : j ≠ i := by
          intro h
          exact hi (h ▸ hj)
        rw [Matrix.updateRow_ne hn]
        exact hs j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases hn : j = i
        · subst j
          rw [Matrix.updateRow_self]
          exact hw
        rw [Matrix.updateRow_ne hn]
        exact ht j (by simp [hn, hj])
    have hd : A.det = (A.updateRow i u).det + (A.updateRow i v).det := by
      rw [← Matrix.det_updateRow_add, ← he, Matrix.updateRow_eq_self]
    rw [hd, Finset.card_insert_of_notMem hi, pow_succ, mul_two]
    exact (abs_add_le _ _).trans (add_le_add (hr u hu) (hr v hv))

theorem mixed_bound (A : Matrix (Fin m) (Fin m) ℤ) (h : ∀ i, mixed (A i)) :
    |A.det| ≤ 2 ^ m := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    stage_bound Finset.univ A (fun i _ => h i)
      (fun i hi => False.elim (hi (Finset.mem_univ i)))

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
