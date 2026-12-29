module

public import Cyc22EraseSegreFreePower

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {s : R} {u : Index → R} {n : ℕ}

theorem top_exact (N : Powers)
    (drop : ∀ z, ∃ y, Level s u (N z + 1) y ∧ u z ^ (N z+1) = s*y)
    (e : Powers) (exactSize : weightSum e = weightSum N + 1) :
    ∃ y, Level s u (weightSum N + 1) y ∧ word u e = s*y := by
  have ok : ¬ weightSum e ≤ weightSum N := by
    rw [exactSize]
    exact Nat.not_succ_le_self _
  have excess : ∃ z : Index, N z + 1 ≤ e z := by
    by_contra bad
    apply ok
    unfold weightSum
    apply Finset.sum_le_sum
    intro z _
    exact le_of_not_gt (fun h => bad ⟨z,Nat.succ_le_of_lt h⟩)
  obtain ⟨z,hz⟩ := excess
  let k := N z + 1
  let f : Powers := fun y => e y - spikeExp z k y
  have split : f + spikeExp z k = e := by
    funext y
    change e y - spikeExp z k y + spikeExp z k y = e y
    apply Nat.sub_add_cancel
    by_cases h : y = z
    · subst y
      simpa [spikeExp,k] using hz
    · simp [spikeExp,h]
  have size : weightSum f + N z = weightSum N := by
    have h : weightSum (f + spikeExp z k) = weightSum N + 1 := by rw [split,exactSize]
    rw [plus_size,spike_size] at h
    exact Nat.succ.inj h
  have read : word u e = word u f * u z ^ (N z+1) := by
    rw [← split,word_add,word_spike]
  obtain ⟨B,hB,eqB⟩ := drop z
  have small : Level s u (weightSum f) (word u f) := by
    have h : Level s u (weightSum f) (ev s 1 * word u f) := .mono 1 f (Nat.le_refl _)
    rwa [map_one,one_mul] at h
  have hi := small.mul hB
  rw [← Nat.add_assoc,size] at hi
  exact ⟨_,hi,by rw [read,eqB,mul_left_comm]⟩

/-- Padding uses the actual (0,0) letter 1+s c. The correction
    s*c times the old word is already in s times the same pool. -/
theorem pad (c : ℂ) (anchor : u (0,0) = 1 + s * algebraMap ℂ R c)
    (top : ∀ e, weightSum e = n → ∃ y, Level s u n y ∧ word u e = s*y)
    (k : ℕ) (e : Powers) (size : weightSum e + k = n) :
    ∃ y, Level s u n y ∧ word u e = s*y := by
  induction k generalizing e with
  | zero => exact top e (by simpa only [Nat.add_zero] using size)
  | succ k ih =>
    let f := e + spikeExp (0,0) 1
    have fsize : weightSum f + k = n := by
      change weightSum (e + spikeExp (0,0) 1) + k = n
      rw [plus_size,spike_size,Nat.add_assoc,Nat.add_comm 1 k]
      exact size
    obtain ⟨B,hB,read⟩ := ih f fsize
    change word u (e + spikeExp (0,0) 1) = _ at read
    rw [word_add,word_spike,pow_one,anchor] at read
    have small : Level s u n (word u e) := by
      have le : weightSum e ≤ n := (Nat.le_add_right _ _).trans size.le
      have h : Level s u n (ev s 1 * word u e) := .mono 1 e le
      rwa [map_one,one_mul] at h
    refine ⟨_,hB.add (Level.times (-c) small),?_⟩
    calc
      _ = word u e * (1+s*algebraMap ℂ R c) + s*(algebraMap ℂ R (-c) * word u e) := by
        rw [map_neg]; ring
      _ = _ := by rw [read,mul_add]

theorem all_s (c : ℂ) (anchor : u (0,0) = 1 + s * algebraMap ℂ R c)
    (top : ∀ e, weightSum e = n → ∃ y, Level s u n y ∧ word u e = s*y)
    {x : R} (h : Level s u n x) : ∃ y, Level s u n y ∧ x = s*y := by
  induction h with
  | mono P e he =>
    obtain ⟨y,hy,read⟩ := pad c anchor top (n-weightSum e) e
      ((Nat.add_comm _ _).trans (Nat.sub_add_cancel he))
    exact ⟨_,Level.scale P hy,by rw [read,mul_left_comm]⟩
  | add _ _ ha hb =>
    obtain ⟨y,hy,ey⟩ := ha
    obtain ⟨z,hz,ez⟩ := hb
    exact ⟨_,hy.add hz,by rw [ey,ez,mul_add]⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
