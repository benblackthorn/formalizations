module

public import ADResults

/-! # Fixed and slowly growing moduli for matching vector families

Consequences stated just after Theorem 1.3 (`matching_holds`), recorded in claim `fixed`.
The bounded-torsion estimate is proved in `ADMarton`.

* The empty list satisfies the size bound for every modulus, dimension and exponent
  (`matching_empty`); this needs no premise.
* For nonempty lists Theorem 1.3 bounds the log size by `m ^ C √d` (`matching_log_bound`).
  For each fixed `m` this is `O_m(√d)` (`matching_fixed`), here in every dimension.
* For `m = d ^ o(1)`, with arbitrary prime factors, the log size is at most `d ^ (1/2 + o(1))`.
  `matching_moving` gives the uniform form: for every `ε > 0` some `δ > 0` works for all
  moduli `2 ≤ m ≤ d ^ δ`. `matching_moving_atTop` restates it along `d → ∞` for any modulus
  sequence with `m d = d ^ o(1)`.
* The unit vectors and their complements form an ordinary nonempty matching family of size `d`
  (`unitFamily_matching`, `exists_nonempty_matching`), also inside the moving-modulus range
  (`matching_moving_witness`).

The trivial bound `log N ≤ d log m` (claim `trivial-matching`) is `matching_bits_le` and the
crossover `m ^ C √d < d log m` for `d > m ^ (2C) / (log m) ^ 2` (claim `matching-crossover`) is
`matching_crossover`; both are already in the integrated sources. -/

public section
noncomputable section

namespace ApproximateDuality

/-! ## From the size bound to the log size -/

/-- A size bound `N ≤ 2 ^ b` for a nonempty list gives the log size bound `log₂ N ≤ b`. -/
theorem bits_le_of_le_two_rpow {N : ℕ} {b : ℝ} (hN : 1 ≤ N) (h : (N : ℝ) ≤ (2 : ℝ) ^ b) :
    bits N ≤ b :=
  calc bits N ≤ bits ((2 : ℝ) ^ b) := bits_le_bits (by exact_mod_cast hN) h
    _ = b := bits_rpow_two b

/-- **Theorem 1.3 in bits.** A nonempty matching family modulo `m ≥ 2` in dimension `d ≥ 1`
has log size at most `m ^ C √d`, with `C` uniform in the modulus. -/
theorem matching_log_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ m d N : ℕ, 2 ≤ m → 1 ≤ d →
    1 ≤ N → ∀ u v : Fin N → Fin d → ZMod m, (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
    bits N ≤ (m : ℝ) ^ C * Real.sqrt d := by
  obtain ⟨C, hC, h⟩ := matching_holds
  exact ⟨C, hC, fun m d N hm2 hd hN u v huv =>
    bits_le_of_le_two_rpow hN (h m d N hm2 hd u v huv)⟩

/-! ## The empty list and fixed moduli -/

/-- **The empty list.** The empty family is a matching family, vacuously, and its size `0`
satisfies the bound `2 ^ (m ^ C √d)` for every modulus, dimension and exponent. -/
theorem matching_empty (m d : ℕ) (C : ℝ) (u v : Fin 0 → Fin d → ZMod m) :
    (∀ i j, dot (u i) (v j) = 0 ↔ i = j) ∧
      ((0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ C * Real.sqrt d) :=
  ⟨fun i => i.elim0, by rw [Nat.cast_zero]; exact (Real.rpow_pos_of_pos two_pos _).le⟩

/-- **Fixed modulus.** For each fixed `m ≥ 2` the log size of a nonempty matching family in
dimension `d` is `O_m(√d)`, with constant `m ^ C`. In dimension zero the family has a single
element, by the trivial bound. -/
theorem matching_fixed (m : ℕ) (hm2 : 2 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ ∀ d N : ℕ, 1 ≤ N → ∀ u v : Fin N → Fin d → ZMod m,
      (∀ i j, dot (u i) (v j) = 0 ↔ i = j) → bits N ≤ A * Real.sqrt d := by
  obtain ⟨C, _, h⟩ := matching_log_bound
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(m : ℝ) ^ C, Real.rpow_pos_of_pos hm0 C, fun d N hN u v huv => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : NeZero m := ⟨by omega⟩
    have h0 := matching_bits_le u v huv hN
    simpa using h0
  · exact h m d N hm2 hd hN u v huv

/-! ## Slowly growing moduli -/

/-- **Moving modulus, uniform form.** For every `ε > 0` there is `δ > 0` such that every
nonempty matching family modulo `m` in dimension `d ≥ 1` with `2 ≤ m ≤ d ^ δ` has log size at
most `d ^ (1/2 + ε)`. The modulus may have arbitrary prime factors. -/
theorem matching_moving : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ m d N : ℕ, 2 ≤ m → 1 ≤ d → (m : ℝ) ≤ (d : ℝ) ^ δ → 1 ≤ N →
    ∀ u v : Fin N → Fin d → ZMod m, (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
    bits N ≤ (d : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, h⟩ := matching_log_bound
  intro ε hε
  refine ⟨ε / C, div_pos hε (by linarith), fun m d N hm2 hd hmd hN u v huv => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hmC : (m : ℝ) ^ C ≤ (d : ℝ) ^ ε :=
    calc (m : ℝ) ^ C ≤ ((d : ℝ) ^ (ε / C)) ^ C :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hmd (by linarith)
      _ = (d : ℝ) ^ ε := by
          rw [← Real.rpow_mul hd0.le, div_mul_cancel₀ _ (by linarith : C ≠ 0)]
  calc bits N ≤ (m : ℝ) ^ C * Real.sqrt d := h m d N hm2 hd hN u v huv
    _ ≤ (d : ℝ) ^ ε * Real.sqrt d := mul_le_mul_of_nonneg_right hmC (Real.sqrt_nonneg _)
    _ = (d : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd0, add_comm]

/-- **Moving modulus as `d → ∞`.** Let `mod d ≥ 2` be a modulus for each dimension with
`mod d = d ^ o(1)`, that is `mod d ≤ d ^ δ` eventually for each `δ > 0`. Then for every
`ε > 0`, eventually every nonempty matching family modulo `mod d` in dimension `d` has log size
at most `d ^ (1/2 + ε)`, so the log size is `d ^ (1/2 + o(1))`. -/
theorem matching_moving_atTop (mod : ℕ → ℕ) (hmod : ∀ d, 2 ≤ mod d)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ d in Filter.atTop, (mod d : ℝ) ≤ (d : ℝ) ^ δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d in Filter.atTop, ∀ N : ℕ, 1 ≤ N →
      ∀ u v : Fin N → Fin d → ZMod (mod d), (∀ i j, dot (u i) (v j) = 0 ↔ i = j) →
      bits N ≤ (d : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := matching_moving ε hε
  filter_upwards [hsmall δ hδ, Filter.eventually_ge_atTop 1] with d hd hd1 N hN u v huv
  exact h (mod d) d N (hmod d) hd1 hd hN u v huv

/-! ## An ordinary nonempty family -/

/-- Left vectors of the coordinate family: `u i` is the `i`-th unit vector. -/
def unitFamily (m d : ℕ) (i : Fin d) : Fin d → ZMod m := fun k => if k = i then 1 else 0

/-- Right vectors of the coordinate family: `v j` has a zero at coordinate `j` and ones
elsewhere. -/
def coUnitFamily (m d : ℕ) (j : Fin d) : Fin d → ZMod m := fun k => if k = j then 0 else 1

/-- The dot product `u i · v j` of the coordinate family is the `i`-th coordinate of `v j`. -/
theorem dot_unitFamily (m d : ℕ) (i j : Fin d) :
    dot (unitFamily m d i) (coUnitFamily m d j) = if i = j then 0 else 1 := by
  unfold dot unitFamily coUnitFamily
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- **An ordinary nonempty family.** For every modulus `m ≥ 2` the unit vectors and their
complements form a matching family of size `d`. -/
theorem unitFamily_matching {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    ∀ i j, dot (unitFamily m d i) (coUnitFamily m d j) = 0 ↔ i = j := by
  have : Fact (1 < m) := ⟨by omega⟩
  intro i j
  rw [dot_unitFamily]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- Nonempty matching families exist for every modulus `m ≥ 2` and dimension `d ≥ 1`, so the
nonempty case of the bounds above is not vacuous. -/
theorem exists_nonempty_matching {m : ℕ} (hm : 2 ≤ m) {d : ℕ} (hd : 1 ≤ d) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ u v : Fin N → Fin d → ZMod m, ∀ i j, dot (u i) (v j) = 0 ↔ i = j :=
  ⟨d, hd, unitFamily m d, coUnitFamily m d, unitFamily_matching hm d⟩

/-- The moving-modulus range is not vacuous: for every `δ > 0` the modulus `2` satisfies
`2 ≤ d ^ δ` in some dimension `d ≥ 1`, where the coordinate family is a nonempty matching
family. -/
theorem matching_moving_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, 1 ≤ d ∧ ((2 : ℕ) : ℝ) ≤ (d : ℝ) ^ δ ∧
      ∀ i j, dot (unitFamily 2 d i) (coUnitFamily 2 d j) = 0 ↔ i = j := by
  have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / δ) := Real.one_le_rpow one_le_two (by positivity)
  refine ⟨⌈(2 : ℝ) ^ (1 / δ)⌉₊, ?_, ?_, unitFamily_matching le_rfl _⟩
  · exact_mod_cast (hb.trans (Nat.le_ceil _))
  · calc ((2 : ℕ) : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hδ.ne', Real.rpow_one]
          norm_num
      _ ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ^ δ :=
          Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hδ.le

end ApproximateDuality
