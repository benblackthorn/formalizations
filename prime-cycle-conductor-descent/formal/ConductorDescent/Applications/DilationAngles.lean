module

public import ConductorDescent.Applications.DilationSupport
public import ConductorDescent.Applications.DilationSums

/-!
# From centered integers to real angles

Choose the centered integer representative of each powered label.
When the certified lift keeps equal differences equal, multiplying
by an argument of the generator gives compatible real angles.
-/

public section

namespace ConductorDescent.Dilation

variable {q : ℕ} [NeZero q] {ζ : ℂ} {S : Finset ℂ}

private theorem centered (hζ : IsPrimitiveRoot ζ q) (i : ℕ) :
    ∃ t : ℤ, t.natAbs = size q i ∧ ζ ^ t = ζ ^ i := by
  have h := Nat.mod_lt i (NeZero.pos q)
  rw [pow_eq_pow_mod i hζ.pow_eq_one]
  by_cases he : i % q ≤ q / 2
  · exact ⟨↑(i % q), by unfold size; omega, zpow_natCast _ _⟩
  refine ⟨↑(i % q) - ↑q, by unfold size; omega, ?_⟩
  rw [zpow_sub₀ (hζ.ne_zero (NeZero.ne q)), zpow_natCast, zpow_natCast,
    hζ.pow_eq_one, div_one]

private theorem integer_lift (hζ : IsPrimitiveRoot ζ q) (hS : ∀ x ∈ S, x ^ q = 1)
    (d : ℕ) (x : ℂ) :
    ∃ t : ℤ, (x = 1 → t = 0) ∧
      (x ∈ S → Admits q d (classes q ζ S) t ∧ ζ ^ t = x ^ d) := by
  by_cases hx : x = 1
  · exact ⟨0, fun _ => rfl, fun _ => ⟨Or.inl rfl, by simp [hx]⟩⟩
  by_cases hm : x ∈ S
  · obtain ⟨a, ha, he⟩ := representative hζ hm (hS _ hm) hx
    obtain ⟨t, ht, hu⟩ := centered hζ (d * a)
    rw [Nat.mul_comm, pow_mul] at hu
    rcases he with h | h
    · exact ⟨t, fun e => (hx e).elim, fun _ => ⟨Or.inr ⟨a, ha, ht⟩, by rw [hu, h]⟩⟩
    exact ⟨-t, fun e => (hx e).elim, fun _ =>
      ⟨Or.inr ⟨a, ha, by rwa [Int.natAbs_neg]⟩, by rw [zpow_neg, hu, h, inv_pow, inv_inv]⟩⟩
  exact ⟨0, fun _ => rfl, fun h => (hm h).elim⟩

private theorem congruence (hζ : IsPrimitiveRoot ζ q) {d : ℕ} {t : ℂ → ℤ}
    (ht : ∀ x ∈ S, ζ ^ t x = x ^ d)
    {x y z w : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (he : x / y = z / w) : (q : ℤ) ∣ t x + t w - (t z + t y) := by
  have hne := hζ.ne_zero (NeZero.ne q)
  have hd : (q : ℤ) ∣ (t x - t y) - (t z - t w) := by
    apply (hζ.zpow_eq_one_iff_dvd _).mp
    rw [zpow_sub₀ hne, div_eq_one_iff_eq (zpow_ne_zero _ hne), zpow_sub₀ hne,
      zpow_sub₀ hne, ht _ hx, ht _ hy, ht _ hz, ht _ hw, ← div_pow, ← div_pow, he]
  rw [show t x + t w - (t z + t y) = (t x - t y) - (t z - t w) by omega]
  exact hd

/-- An admissible multiplier gives real lifts respecting all pairwise ratios. -/
theorem compatible (hζ : IsPrimitiveRoot ζ q) (hS : ∀ x ∈ S, x ^ q = 1)
    (hf : Lifts q (classes q ζ S)) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ ∃ h : ℂ → ℝ, CompatibleAngles S d h := by
  obtain ⟨d, hd, hl, hf⟩ := hf
  choose t ht hu using integer_lift hζ hS d
  refine ⟨d, hd, hl, fun x => (t x : ℝ) * ζ.arg, ?_, ?_, ?_⟩
  · rw [ht _ rfl, Int.cast_zero, zero_mul]
  · intro x hx _
    rw [← turn_zpow, turn_arg (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one
      (NeZero.ne q)), (hu _ hx).2]
  intro x y z w hx hy hz hw _ _ _ _ he
  have hg := congruence (t := t) (d := d) hζ (fun v hv => (hu v hv).2) hx hy hz hw he
  have hh := hf _ _ _ _ (hu _ hx).1 (hu _ hw).1 (hu _ hz).1 (hu _ hy).1 hg
  rw [← sub_mul, ← sub_mul, ← Int.cast_sub, ← Int.cast_sub,
    show t x - t y = t z - t w by omega]

end ConductorDescent.Dilation
