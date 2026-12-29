module

public import Cyc22EraseSegreClear

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ} {x : Critical q central}

/-- Strict total-degree descent. N z = 0 is allowed, and at such a
    position one already removes the first occurrence of Z_z. -/
theorem shrink_mono (N : Powers)
    (drop : ∀ z, Degree q (N z) (Z q z ^ (N z+1)))
    (n : ℕ) (big : weightSum N ≤ n)
    (c : ℂ) (e : Powers) (he : weightSum e ≤ n+1) :
    Degree q n (algebraMap ℂ (Critical q central) c * factorWord q e) := by
  by_cases ok : weightSum e ≤ n
  · exact .mono c e ok
  have exactSize : weightSum e = n+1 :=
    Nat.le_antisymm he (Nat.succ_le_of_lt (lt_of_not_ge ok))
  have excess : ∃ z : Index, N z + 1 ≤ e z := by
    by_contra bad
    have small : weightSum e ≤ weightSum N := by
      unfold weightSum
      apply Finset.sum_le_sum
      intro z _
      exact le_of_not_gt (fun h => bad ⟨z,Nat.succ_le_of_lt h⟩)
    exact ok (small.trans big)
  obtain ⟨z,hz⟩ := excess
  let k := N z + 1
  let f : Powers := fun y => e y - spikeExp z k y
  have eqn : f + spikeExp z k = e := by
    funext y
    change e y - spikeExp z k y + spikeExp z k y = e y
    apply Nat.sub_add_cancel
    by_cases h : y = z
    · subst y
      simpa [spikeExp,k] using hz
    · simp [spikeExp,h]
  have size : weightSum f + N z = n := by
    have t : weightSum (f + spikeExp z k) = n+1 := by rw [eqn,exactSize]
    rw [plus_size,spike_size] at t
    exact Nat.succ.inj t
  have read : factorWord q e = factorWord q f * Z q z ^ (N z+1) := by
    rw [← eqn,plus_word,spike_word]
  have small : Degree q (weightSum f)
      (algebraMap ℂ (Critical q central) c * factorWord q f) :=
    .mono c f (Nat.le_refl _)
  have h := small.mul (drop z)
  rw [size,mul_assoc] at h
  rw [read]
  exact h

theorem shrink (N : Powers)
    (drop : ∀ z, Degree q (N z) (Z q z ^ (N z+1)))
    (n : ℕ) (big : weightSum N ≤ n) (h : Degree q (n+1) x) : Degree q n x := by
  induction h with
  | mono c e he => exact shrink_mono N drop n big c e he
  | add _ _ ha hb => exact .add ha hb

theorem bounded (N : Powers)
    (drop : ∀ z, Degree q (N z) (Z q z ^ (N z+1)))
    (n : ℕ) (h : Degree q n x) : Degree q (weightSum N) x := by
  induction n generalizing x with
  | zero => exact h.weak (Nat.zero_le _)
  | succ n ih =>
    by_cases small : n+1 ≤ weightSum N
    · exact h.weak small
    · exact ih (shrink N drop n
        (le_of_not_gt (fun t => small (Nat.succ_le_of_lt t))) h)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
