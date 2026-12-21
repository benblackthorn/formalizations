module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADRate
import ADBinary
import ADProjection
import ADFourier

/-! # The relative estimate (Lemma 8.1, Section 8.1)

Quotient estimates and length arithmetic for Lemma `lem:rel`. Let `Y` be spread with
parameter `b` on a group killed by `q`.

* Spread passes to images along surjective homomorphisms (`isSpread.image`), and the
  one-entry list of a law spread with parameter `b` has minimum `M_{1/b}` at least the log
  order of the group (`cost_of_spread`).
* Applying Lemma 4.1 (`nineAt`) at `s = 1/b` in every quotient shows that the law `P` of
  `j ≥ q^C / b` independent copies of `Y` is spread with parameter `0.9` (`isSpread_power`).
* By Parseval for repeated sums, `R` independent copies of `P` have the collision entropy of
  `R j` independent copies of `Y` (`collision_power_power`), and the collision entropy of
  independent copies increases with their number (`collision_power_mono`).

Given the analytic step for laws spread with parameter `0.9` at `R = 2a + 1` copies with `a`
even and `a ≥ 8 q^C`, these give the relative estimate with exponent `2C + 6`
(`relative_of_deficit`). -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- Spread passes to the image along a surjective homomorphism: the preimage of a subgroup has
the same index, and the quotient collision entropy is unchanged. -/
theorem isSpread.image {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    {p : Law G} {b : ℝ} (hp : isSpread p b) (φ : G →+ D) (hφ : Function.Surjective φ) :
    isSpread (Law.map p φ) b := by
  intro B
  have h1 := bits_index B
  have h2 := bits_index (B.comap φ)
  rw [B.index_comap_of_surjective hφ] at h2
  have h := hp (B.comap φ)
  have e : bits (Fintype.card D) - logSize B = bits (Fintype.card G) - logSize (B.comap φ) := by
    linarith
  rw [collision_image, e]
  exact h

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- The quotient collision entropy modulo the trivial subgroup is the collision entropy. -/
theorem collision_bot (r : Law G) : collision r ⊥ = -bits (∑ z, r.mass z ^ 2) := by
  simp only [collision, cosetMass_bot, sq]

/-- For a law spread with parameter `b`, every test subgroup of the one-entry list costs at
least the log order of the group at `s = 1/b`. -/
theorem cost_of_spread {p : Law G} {b : ℝ} (hp : isSpread p b) (hb : 0 < b)
    (B : AddSubgroup G) : bits (Fintype.card G) ≤ costM (fun _ : Fin 1 => p) (1 / b) B := by
  rw [costM, Fintype.sum_unique, ← sub_le_iff_le_add', one_div, ← div_eq_inv_mul,
    le_div_iff₀ hb, mul_comm]
  exact hp B

/-- The repeated collision entropy of a one-entry list is the collision entropy of independent
copies of its law. -/
theorem repeatedCollision_single (p : Law G) (t : ℕ) :
    repeatedCollision (fun _ : Fin 1 => p) t =
      -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2) := by
  have he : repeatedMass (fun _ : Fin 1 => p) t = sumMass (fun _ : Fin t => p) := by
    funext z
    simp only [repeatedMass, sumMass_fin_one]
    rfl
  rw [repeatedCollision, he]

/-- The collision entropy of independent copies of a law increases with their number. -/
theorem collision_power_mono (p : Law G) {s t : ℕ} (hst : s ≤ t) :
    -bits (∑ z, sumMass (fun _ : Fin s => p) z ^ 2) ≤
      -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2) := by
  rw [← repeatedCollision_single, ← repeatedCollision_single]
  exact repeatedCollision_mono _ hst

/-- `R` independent copies of the law of `j` independent copies have the collision entropy of
`j R` independent copies, by Parseval for repeated sums. -/
theorem collision_power_power (p : Law G) (j R : ℕ) :
    -bits (∑ z, sumMass (fun _ : Fin R => sumLaw (fun _ : Fin j => p)) z ^ 2) =
      -bits (∑ z, sumMass (fun _ : Fin (j * R) => p) z ^ 2) := by
  obtain ⟨D, _, _, e, he⟩ := exists_perfect G
  have h1 := he.log_parseval_power (sumLaw (fun _ : Fin j => p)) R
  have h2 := he.log_parseval_power p (j * R)
  have hc : ∀ y, ‖weightedCoeff e (sumLaw (fun _ : Fin j => p)) (fun _ => 1) y‖ ^ R =
      ‖weightedCoeff e p (fun _ => 1) y‖ ^ (j * R) := fun y => by
    rw [he.coeff_power, norm_pow, ← pow_mul]
  simp only [hc] at h1
  linarith

/-- Spread `0.9` after enough repetitions: if `p` is spread with parameter `b` on a group
killed by `q`, then the law of `j ≥ q^C / b` independent copies is spread with parameter
`0.9`. In each quotient the one-entry list of the projected law has minimum at least the log
order of the quotient, so Lemma 4.1 applies there at `s = 1/b`. -/
theorem isSpread_power {C : ℝ} (h9 : nineAt C) {q : ℕ} (hq : 2 ≤ q)
    (kill : ∀ x : G, q • x = 0) {p : Law G} {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hp : isSpread p b) {j : ℕ} (hj : (q : ℝ) ^ C / b ≤ j) :
    isSpread (sumLaw (fun _ : Fin j => p)) (9 / 10) := by
  intro B
  obtain ⟨φ, hφ, hker⟩ : ∃ φ : G →+ G ⧸ B, Function.Surjective φ ∧ φ.ker = B :=
    ⟨QuotientAddGroup.mk' B, QuotientAddGroup.mk'_surjective B, QuotientAddGroup.ker_mk' B⟩
  have kill' : ∀ x : G ⧸ B, q • x = 0 := by
    intro x
    obtain ⟨x, rfl⟩ := hφ x
    rw [← map_nsmul, kill, map_zero]
  have hs : (1 : ℝ) ≤ 1 / b := by
    rw [le_div_iff₀ hb]
    linarith
  have h := h9 q hq (G ⧸ B) kill' 1 le_rfl (fun _ => Law.map p φ) (1 / b) _ hs
    (cost_of_spread (hp.image φ hφ) hb) j (by rw [mul_one_div]; exact hj)
  rw [repeatedCollision_single] at h
  have hc : collision (sumLaw (fun _ : Fin j => p)) B =
      -bits (∑ w, sumMass (fun _ : Fin j => Law.map p φ) w ^ 2) := by
    have h1 := collision_image φ (sumLaw (fun _ : Fin j => p)) ⊥
    rw [AddMonoidHom.comap_bot, hker] at h1
    rw [← h1, ← sumLaw_image, collision_bot, sumLaw_mass]
  have hi := bits_index B
  have hcard : (B.index : ℝ) = (Fintype.card (G ⧸ B) : ℝ) := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hcard] at hi
  rw [hc, ← hi]
  exact h

/-- Lemma 8.1 from the analytic step. If `nineAt C` holds and every law spread with parameter
`0.9` reduces its entropy deficit by a factor four at `2a + 1` copies for every even
`a ≥ 8 q^C`, then the relative estimate holds with exponent `2C + 6`: take `P` the law of
`j = ⌈q^C / b⌉` copies, which is spread with parameter `0.9`, take `a = 2 ⌈4 q^C⌉`, and use
`j (2a + 1) ≤ q^{2C+6} / b`. -/
theorem relative_of_deficit {C : ℝ} (hC : 1 ≤ C) (h9 : nineAt C)
    (hkey : ∀ q : ℕ, 2 ≤ q → ∀ (G : Type) [Fintype G] [AddCommGroup G],
      (∀ x : G, q • x = 0) → ∀ p : Law G, isSpread p (9/10) → ∀ a : ℕ, 0 < a → Even a →
      (q : ℝ) ^ C * 8 ≤ a →
      bits (Fintype.card G) - -bits (∑ z, sumMass (fun _ : Fin (2*a+1) => p) z ^ 2) ≤
      (bits (Fintype.card G) - -bits (∑ z, p.mass z ^ 2)) / 4) :
    ∃ C' : ℝ, 1 ≤ C' ∧ relativeAt C' := by
  refine ⟨2 * C + 6, by linarith, ?_⟩
  intro q hq F _ _ kill p b hb hb1 hp t ht
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hu : (2 : ℝ) ≤ (q : ℝ) ^ C :=
    calc (2 : ℝ) ≤ q := hq2
      _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (q : ℝ) ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  have hw : (q : ℝ) ^ C ≤ (q : ℝ) ^ C / b := le_div_self (by linarith) hb hb1
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, (q : ℝ) ^ C / b ≤ j ∧ (j : ℝ) < (q : ℝ) ^ C / b + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (q : ℝ) ^ C * 4 ≤ m ∧ (m : ℝ) < (q : ℝ) ^ C * 4 + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hj0 : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ j by linarith)
  -- the analytic step at `2a + 1` copies of `P`, with `a = 2m`
  have hk := hkey q hq F kill _ (isSpread_power h9 hq kill hb hb1 hp hj1) (2 * m) (by omega)
    (even_two_mul m) (by push_cast; linarith)
  rw [sumLaw_mass, collision_power_power] at hk
  -- length arithmetic: `j (2a + 1) ≤ q^{2C+6} / b ≤ t`
  have h6 : (64 : ℝ) ≤ (q : ℝ) ^ (6 : ℝ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ (q : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hq2 6
  have hpow : (q : ℝ) ^ (2 * C + 6) / b = (q : ℝ) ^ C * (q : ℝ) ^ (6 : ℝ) * ((q : ℝ) ^ C / b) := by
    rw [show 2 * C + 6 = C + 6 + C by ring, Real.rpow_add hq0, Real.rpow_add hq0]
    ring
  have hlenR : ((j * (2 * (2 * m) + 1) : ℕ) : ℝ) ≤ t := by
    push_cast
    have e1 : (j : ℝ) ≤ 2 * ((q : ℝ) ^ C / b) := by linarith
    have e2 : 2 * (2 * (m : ℝ)) + 1 ≤ 19 * (q : ℝ) ^ C := by linarith
    calc (j : ℝ) * (2 * (2 * (m : ℝ)) + 1) ≤ (2 * ((q : ℝ) ^ C / b)) * (19 * (q : ℝ) ^ C) :=
          mul_le_mul e1 e2 (by positivity) (by linarith)
      _ ≤ (q : ℝ) ^ C * (q : ℝ) ^ (6 : ℝ) * ((q : ℝ) ^ C / b) := by
          nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) ^ C)
            (by linarith : (0 : ℝ) ≤ (q : ℝ) ^ C / b))
            (by linarith : (0 : ℝ) ≤ (q : ℝ) ^ (6 : ℝ) - 38)]
      _ = (q : ℝ) ^ (2 * C + 6) / b := hpow.symm
      _ ≤ t := ht
  have hlen : j * (2 * (2 * m) + 1) ≤ t := by exact_mod_cast hlenR
  -- monotonicity in the number of copies at both ends
  have hmono1 := collision_power_mono p hj0
  simp only [sumMass_fin_one] at hmono1
  have hmono2 := collision_power_mono p hlen
  linarith

end ApproximateDuality
