module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADNoise
public import ADCharacters
public import ADImage
public import ADReturn

/-! Passing from the per-scale estimate of Lemma 4.1 to spread in Section 5. -/

public section
noncomputable section

namespace ApproximateDuality

/-- Multiplying the number of repetitions by four at 2000 steps per digit
costs at most the 8000th power of the killing integer. -/
theorem scale_length {q : ℕ} (hq : 2 ≤ q) :
    4 ^ (2000 * Nat.clog 2 q) ≤ q ^ 8000 := by
  have hq1 : 1 < q := hq
  have hp : 0 < Nat.clog 2 q := Nat.clog_pos one_lt_two hq1
  have hpow : 2 ^ Nat.clog 2 q ≤ q ^ 2 := by
    have h := Nat.pow_pred_clog_lt_self 2 hq1
    calc
      2 ^ Nat.clog 2 q = 2 ^ (Nat.clog 2 q).pred * 2 := by
        rw [← pow_succ, show (Nat.clog 2 q).pred + 1 = Nat.clog 2 q from Nat.succ_pred_eq_of_pos hp]
      _ ≤ q * q := Nat.mul_le_mul h.le hq
      _ = _ := (pow_two _).symm
  have aux (l r : ℕ) (hle : 2^l ≤ q^2) : 4 ^ (r*l) ≤ q ^ (4*r) := by
    calc
      _ = (2 ^ l) ^ (2*r) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]
        congr 1
        ring
      _ ≤ (q ^ 2) ^ (2*r) := Nat.pow_le_pow_left hle _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have h := aux _ 2000 hpow
  rw [show 4 * 2000 = (8000 : ℕ) by rfl] at h
  exact h

/-- A sufficient length for applying the scale argument with a single law. -/
theorem scale_cutoff {q t : ℕ} (hq : 2 ≤ q) {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (ha' : a ≤ 1) (ht : (q : ℝ) ^ (A + 8001) / a ≤ t) :
    4 ^ (2000 * Nat.clog 2 q) * ⌈(q : ℝ) ^ A / a⌉₊ ≤ t := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hu : 1 ≤ (q : ℝ) ^ A / a :=
    (one_le_div ha).2 (ha'.trans (Real.one_le_rpow (by linarith) hA))
  have hc : (⌈(q : ℝ) ^ A / a⌉₊ : ℝ) ≤ q * ((q : ℝ) ^ A / a) := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hu)
    nlinarith
  have hl : ((4 ^ (2000 * Nat.clog 2 q) : ℕ) : ℝ) ≤ (q : ℝ) ^ (8000 : ℕ) := by
    exact_mod_cast scale_length hq
  have h := mul_le_mul hl hc (by positivity) (by positivity)
  rw [show A + 8001 = 8000 + (1 + A) by ring, Real.rpow_add hq0, Real.rpow_add hq0,
    Real.rpow_one, mul_div_assoc, mul_div_assoc] at ht
  have h8 : (q : ℝ) ^ (8000 : ℝ) = (q : ℝ) ^ (8000 : ℕ) := by
    simp
  rw [h8] at ht
  exact_mod_cast h.trans ht

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- A list of length one has its entry's law. -/
theorem sumMass_single (p : Law G) (z : G) : sumMass (fun _ : Fin 1 => p) z = p.mass z := by
  unfold sumMass
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) G).symm]
  have hx (x : G) : (∑ i : Fin 1, (Equiv.funUnique (Fin 1) G).symm x i) = x := by
    rw [Fintype.sum_unique]; rfl
  rw [Finset.sum_eq_single z]
  · rw [ite_eq_left (hx z), Fintype.prod_unique]
    rfl
  · intro x _ h
    rw [ite_eq_right (fun a => h ((hx x).symm.trans a))]
  · simp

end ApproximateDuality
