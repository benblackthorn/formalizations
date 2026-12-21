module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADLog

/-! # The lower estimate in the mixing formula

The first inequality of Theorem 1.4 (`thm:mix`): for independent draws `X₁, …, X_t` and any
subgroup `B`, the collision entropy of `∑ⱼ Xⱼ` is at most `log |B| + ∑ⱼ H₂(q_B Xⱼ)`.
Termwise collisions modulo `B` force a collision of the sums modulo `B`, and by
Cauchy–Schwarz on each fibre a collision modulo `B` lifts to an exact collision up to a
factor `|B|`. Applied to repeated lists this also gives the upper estimate
`H₂(P^{*t}) ≤ M_t` of Theorem 1.5 (`thm:rate`), together with its order clause
`H_∞ ≤ H₂`. These hold for every finite abelian group and every length of list, with no
exponent hypothesis and without `marton`. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

/-! ## Finite laws and their images -/

section Laws

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-- Laws are determined by their masses. -/
theorem Law.ext {μ ν : Law Ω} (h : ∀ x, μ.mass x = ν.mass x) : μ = ν := by
  cases μ; cases ν; congr 1; exact funext h

/-- Product of two finite laws. -/
@[expose] def Law.prod (p : Law Ω) (r : Law Ω') : Law (Ω × Ω') where
  mass w := p.mass w.1 * r.mass w.2
  nonneg w := mul_nonneg (p.nonneg _) (r.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, r.total, mul_one, p.total]

/-- Masses of a product law. -/
theorem Law.prod_mass (p : Law Ω) (r : Law Ω') (w : Ω × Ω') :
    (p.prod r).mass w = p.mass w.1 * r.mass w.2 := rfl

/-- The law of an image counts the full mass of each fibre. -/
@[expose] def Law.map {I J : Type} [Fintype I] [Fintype J] (p : Law I) (f : I → J) : Law J where
  mass y := ∑ x, if f x = y then p.mass x else 0
  nonneg _ := Finset.sum_nonneg fun x _ => by split <;> simp [p.nonneg]
  total := by
    rw [Finset.sum_comm]
    simp [p.total]

/-- Summing a function of the label against a weighted image measure. -/
theorem sum_image_mul {I G R : Type} [Fintype I] [Fintype G] [CommSemiring R]
    (φ : I → G) (w : I → R) (k : G → R) :
    ∑ x, (∑ i, if φ i = x then w i else 0) * k x = ∑ i, w i * k (φ i) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

end Laws

/-! ## Sums of independent draws -/

/-- A single draw. -/
theorem sumMass_fin_one {G : Type} [Fintype G] [AddCommGroup G] (P : Fin 1 → Law G) (z : G) :
    sumMass P z = (P 0).mass z := by
  unfold sumMass
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) G) _
    (fun y => if y = z then (P 0).mass y else 0) fun xs => by simp]
  simp

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Integrating a function against the law of the sum of independent draws. -/
theorem sum_sumMass_mul {t : ℕ} (p : Fin t → Law G) (F : G → ℝ) :
    ∑ z, sumMass p z * F z = ∑ xs : Fin t → G, (∏ i, (p i).mass (xs i)) * F (∑ i, xs i) := by
  exact sum_image_mul (fun xs : Fin t → G => ∑ i, xs i) (fun xs => ∏ i, (p i).mass (xs i)) F

/-- The law of a sum of independent draws is nonnegative. -/
theorem sumMass_nonneg {t : ℕ} (p : Fin t → Law G) (z : G) : 0 ≤ sumMass p z := by
  unfold sumMass
  refine Finset.sum_nonneg fun xs _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => (p i).nonneg _
  · exact le_rfl

/-- The law of a sum of independent draws has total mass one. -/
theorem sumMass_total {t : ℕ} (p : Fin t → Law G) : ∑ z, sumMass p z = 1 := by
  have h := sum_sumMass_mul p (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => (p i).total

/-- The law of the sum of independent draws with the given laws. -/
def sumLaw {t : ℕ} (p : Fin t → Law G) : Law G where
  mass := sumMass p
  nonneg := sumMass_nonneg p
  total := sumMass_total p

/-- The mass function of `sumLaw` is `sumMass`. -/
@[simp] theorem sumLaw_mass {t : ℕ} (p : Fin t → Law G) : (sumLaw p).mass = sumMass p := by
  rfl

/-- The probability of a collision modulo `B`, written as a double sum over pairs. -/
theorem collisionMass_eq (r : Law G) (B : AddSubgroup G) :
    ∑ x, r.mass x * cosetMass r B x =
      ∑ x, ∑ z, if z - x ∈ B then r.mass x * r.mass z else 0 := by
  unfold cosetMass
  simp only [Finset.mul_sum, mul_ite, mul_zero]

/-- Termwise collisions modulo `B` force a collision of the sums modulo `B`: the product of
the quotient collision probabilities is at most that of the sum. -/
theorem prod_collisionMass_le {t : ℕ} (p : Fin t → Law G) (B : AddSubgroup G) :
    ∏ j, ∑ x, (p j).mass x * cosetMass (p j) B x ≤
      ∑ x, (sumLaw p).mass x * cosetMass (sumLaw p) B x := by
  -- Expand the product of double sums into a double sum over pairs of tuples.
  have hprod : ∏ j, ∑ x, (p j).mass x * cosetMass (p j) B x =
      ∑ xs : Fin t → G, ∑ ys : Fin t → G, ∏ j,
        (if ys j - xs j ∈ B then (p j).mass (xs j) * (p j).mass (ys j) else 0) := by
    simp_rw [collisionMass_eq]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [Fintype.prod_sum]
  -- Push the collision probability of the sum back to pairs of tuples.
  have hsum : ∑ x, (sumLaw p).mass x * cosetMass (sumLaw p) B x =
      ∑ xs : Fin t → G, ∑ ys : Fin t → G, (∏ i, (p i).mass (xs i)) *
        ((∏ i, (p i).mass (ys i)) * if ∑ i, ys i - ∑ i, xs i ∈ B then 1 else 0) := by
    have hcoset : ∀ u, cosetMass (sumLaw p) B u =
        ∑ ys : Fin t → G, (∏ i, (p i).mass (ys i)) *
          if ∑ i, ys i - u ∈ B then 1 else 0 := by
      intro u
      rw [← sum_sumMass_mul p (fun v => if v - u ∈ B then 1 else 0)]
      simp only [cosetMass, sumLaw_mass, mul_ite, mul_one, mul_zero]
    simp only [sumLaw_mass]
    simp_rw [hcoset]
    rw [sum_sumMass_mul p (fun u => ∑ ys : Fin t → G, (∏ i, (p i).mass (ys i)) *
      if ∑ i, ys i - u ∈ B then 1 else 0)]
    simp only [Finset.mul_sum]
  rw [hprod, hsum]
  refine Finset.sum_le_sum fun xs _ => Finset.sum_le_sum fun ys _ => ?_
  by_cases h : ∀ j, ys j - xs j ∈ B
  · have hmem : ∑ i, ys i - ∑ i, xs i ∈ B := by
      rw [← Finset.sum_sub_distrib]
      exact AddSubgroup.sum_mem B fun j _ => h j
    rw [ite_eq_left hmem, mul_one, ← Finset.prod_mul_distrib]
    exact le_of_eq (Finset.prod_congr rfl fun j _ => ite_eq_left (h j))
  · obtain ⟨j, hj⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)]
    refine mul_nonneg (Finset.prod_nonneg fun i _ => (p i).nonneg _) ?_
    refine mul_nonneg (Finset.prod_nonneg fun i _ => (p i).nonneg _) ?_
    split_ifs <;> norm_num

/-- Cauchy–Schwarz for a translate: `∑ z, r z * r (z + b) ≤ ∑ z, r z ^ 2`. -/
theorem sum_mul_translate_le (r : G → ℝ) (b : G) :
    ∑ z, r z * r (z + b) ≤ ∑ z, r z ^ 2 := by
  have htr : ∑ z, r (z + b) ^ 2 = ∑ z, r z ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight b) _ _ fun _ => rfl
  have hpt : ∀ z, 2 * (r z * r (z + b)) ≤ r z ^ 2 + r (z + b) ^ 2 := fun z => by
    nlinarith [sq_nonneg (r z - r (z + b))]
  have h2 : 2 * ∑ z, r z * r (z + b) ≤ ∑ z, r z ^ 2 + ∑ z, r (z + b) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => hpt z
  rw [htr] at h2
  linarith

/-- The number of elements of `B`, as a sum of indicators over the ambient group. -/
theorem natCard_eq_sum_mem (B : AddSubgroup G) :
    (Nat.card B : ℝ) = ∑ b : G, if b ∈ B then 1 else 0 := by
  rw [← Finset.natCast_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Lifting a collision modulo `B` costs at most a factor `|B|`: by Cauchy–Schwarz on each
fibre, the collision probability modulo `B` is at most `|B|` times the collision
probability. -/
theorem collisionMass_le_card_mul (r : Law G) (B : AddSubgroup G) :
    ∑ x, r.mass x * cosetMass r B x ≤ (Nat.card B : ℝ) * ∑ z, r.mass z ^ 2 := by
  rw [collisionMass_eq]
  -- Substitute `z = x + b` in the inner sum and exchange the order of summation.
  have hsub : ∀ x, (∑ z, if z - x ∈ B then r.mass x * r.mass z else 0) =
      ∑ b, if b ∈ B then r.mass x * r.mass (x + b) else 0 := fun x =>
    (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun b => by simp).symm
  simp_rw [hsub]
  rw [Finset.sum_comm, natCard_eq_sum_mem, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with hb
  · rw [one_mul]
    simpa [add_comm] using sum_mul_translate_le r.mass b
  · simp

omit [AddCommGroup G] in
/-- A probability law has positive collision probability. -/
theorem sum_sq_mass_pos (r : Law G) : 0 < ∑ z, r.mass z ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z, 0 < r.mass z := by
    by_contra h
    have := Finset.sum_nonpos fun z (_ : z ∈ Finset.univ) => not_lt.mp (not_exists.mp h z)
    rw [r.total] at this
    norm_num at this
  exact Finset.sum_pos' (fun z _ => sq_nonneg _) ⟨z, Finset.mem_univ z, pow_pos hz 2⟩

/-- A probability law has positive collision probability modulo any subgroup. -/
theorem collisionMass_pos (r : Law G) (B : AddSubgroup G) :
    0 < ∑ x, r.mass x * cosetMass r B x := by
  refine lt_of_lt_of_le (sum_sq_mass_pos r) (Finset.sum_le_sum fun x _ => ?_)
  rw [sq]
  refine mul_le_mul_of_nonneg_left ?_ (r.nonneg x)
  unfold cosetMass
  have hle := Finset.single_le_sum (f := fun z => if z - x ∈ B then r.mass z else 0)
    (fun z _ => by split_ifs <;> simp [r.nonneg]) (Finset.mem_univ x)
  simpa using hle

/-- **Lower estimate of Theorem 1.4.** For any finite list of independent laws and any
subgroup `B`, the collision entropy of the sum is at most `logSize B` plus the sum of the
collision entropies modulo `B`. -/
theorem mixing_lower {t : ℕ} (p : Fin t → Law G) (B : AddSubgroup G) :
    -bits (∑ z, (sumMass p z) ^ 2) ≤ logSize B + ∑ j, collision (p j) B := by
  have hSpos : 0 < ∑ z, (sumMass p z) ^ 2 := sum_sq_mass_pos (sumLaw p)
  have hcpos : ∀ j, 0 < ∑ x, (p j).mass x * cosetMass (p j) B x :=
    fun j => collisionMass_pos (p j) B
  have hcard : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  -- `∏ⱼ cⱼ ≤ |B| · S`, where `cⱼ` are the quotient collision probabilities.
  have hmain := (prod_collisionMass_le p B).trans (collisionMass_le_card_mul (sumLaw p) B)
  simp only [sumLaw_mass] at hmain
  have hbits := bits_le_bits (Finset.prod_pos fun j _ => hcpos j) hmain
  rw [bits_mul hcard.ne' hSpos.ne', bits_prod _ fun j => (hcpos j).ne'] at hbits
  simp only [collision, logSize, Finset.sum_neg_distrib]
  linarith

/-- The quotient collision entropy of a sum is at most the sum of the quotient collision
entropies of the summands. -/
theorem collision_sumLaw_le {t : ℕ} (p : Fin t → Law G) (B : AddSubgroup G) :
    collision (sumLaw p) B ≤ ∑ j, collision (p j) B := by
  have hcpos : ∀ j, 0 < ∑ x, (p j).mass x * cosetMass (p j) B x :=
    fun j => collisionMass_pos (p j) B
  have hbits := bits_le_bits (Finset.prod_pos fun j _ => hcpos j) (prod_collisionMass_le p B)
  rw [bits_prod _ fun j => (hcpos j).ne'] at hbits
  simp only [collision, Finset.sum_neg_distrib]
  linarith

/-- The law of `t` repetitions of a list is the law of the sum of `t` copies of its sum. -/
theorem repeatedMass_eq {k : ℕ} (p : Fin k → Law G) (t : ℕ) (z : G) :
    repeatedMass p t z = sumMass (fun _ : Fin t => sumLaw p) z := by
  rfl

/-- **Upper estimate `H₂(P^{*t}) ≤ M_t` of Theorem 1.5.** For any subgroup `B`, the collision
entropy of `t` independent repetitions of a list is at most `logSize B` plus `t` times the
sum of the collision entropies modulo `B`. -/
theorem repetition_upper {k : ℕ} (p : Fin k → Law G) (t : ℕ) (B : AddSubgroup G) :
    -bits (∑ z, (repeatedMass p t z) ^ 2) ≤ logSize B + t * ∑ i, collision (p i) B := by
  simp_rw [repeatedMass_eq]
  refine (mixing_lower (fun _ : Fin t => sumLaw p) B).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := collision_sumLaw_le p B
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- Min-entropy is at most collision entropy: some point carries mass at least `2^{-H₂}`. -/
theorem exists_two_rpow_le_mass (r : Law G) :
    ∃ z, (2 : ℝ) ^ (-(-bits (∑ z, r.mass z ^ 2))) ≤ r.mass z := by
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ r.mass ⟨0, Finset.mem_univ 0⟩
  refine ⟨z, ?_⟩
  rw [neg_neg, rpow_bits (sum_sq_mass_pos r)]
  calc ∑ y, r.mass y ^ 2 ≤ ∑ y, r.mass y * r.mass z :=
        Finset.sum_le_sum fun y _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hz y (Finset.mem_univ y)) (r.nonneg y)
    _ = r.mass z := by rw [← Finset.sum_mul, r.total, one_mul]

/-- **Order clause `H_∞(P^{*t}) ≤ H₂(P^{*t})` of Theorem 1.5.** Some point carries mass at
least two to the minus the collision entropy of `t` repetitions of a list. -/
theorem repetition_order {k : ℕ} (p : Fin k → Law G) (t : ℕ) :
    ∃ z, (2 : ℝ) ^ (-(-bits (∑ z, (repeatedMass p t z) ^ 2))) ≤ repeatedMass p t z := by
  have h := exists_two_rpow_le_mass (sumLaw fun _ : Fin t => sumLaw p)
  simp only [sumLaw_mass] at h
  simp only [repeatedMass_eq]
  exact h

end ApproximateDuality
