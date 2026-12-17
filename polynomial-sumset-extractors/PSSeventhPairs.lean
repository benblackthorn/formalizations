module

public import PSSeventhData
import Mathlib.Algebra.CharP.Two

/-! The graph of the column features has small nonzero difference fibres. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Seventh

variable {n : ℕ}

private def freq (Q : V n → V n) (i : V n × V n) : V (n + n) :=
  Fin.append (Q i.1) i.1 + Fin.append (Q i.2) i.2

private theorem blocks {Q : V n → V n} {i j : V n × V n} (he : freq Q i = freq Q j) :
    Q i.1 + Q i.2 = Q j.1 + Q j.2 ∧ i.1 + i.2 = j.1 + j.2 := by
  constructor
  · ext k
    simpa only [freq, Pi.add_apply, Fin.append_left] using congrFun he (Fin.castAdd n k)
  · ext k
    simpa only [freq, Pi.add_apply, Fin.append_right] using congrFun he (Fin.natAdd n k)

private theorem vzero (u v : V n) : u + v = 0 ↔ u = v := by
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]

/-- Each collision forces a constant second difference, with the bilinear
term cancelling because the two differences coincide. -/
private theorem constant_second {g : V n → F} {L : V n →ₗ[F] V n →ₗ[F] F}
    {a b : V n → F} {P Q : V n → V n}
    (hm : ∀ x y, g (x + y) + L x y = a x + b y + (x ⬝ᵥ Q y + P x ⬝ᵥ y))
    {i j : V n × V n} (he : freq Q i = freq Q j) (x : V n) :
    second g (i.1 + i.2) (i.1 + j.1) x = b i.1 + b i.2 + (b j.1 + b j.2) := by
  obtain ⟨hQ, hd⟩ := blocks he
  have two (u v z : V n) : g (z + u) + g (z + v) + L z (u + v) =
      b u + b v + (z ⬝ᵥ (Q u + Q v) + P z ⬝ᵥ (u + v)) := by
    rw [map_add, dotProduct_add, dotProduct_add]
    have hu := hm z u
    have hv := hm z v
    grind only
  have hi := two i.1 i.2 (x + i.1)
  have hj := two j.1 j.2 (x + i.1)
  have hz (v : V n) : x + v + v = x := by rw [add_assoc, (vzero _ _).mpr rfl, add_zero]
  have ht : x + (i.1 + j.1) + (i.1 + i.2) = x + i.1 + j.2 := by
    rw [hd, ← add_assoc, ← add_assoc]
    rw [add_assoc (x + i.1) j.1 j.1, (vzero _ _).mpr rfl, add_zero]
  rw [hz, hQ, hd] at hi
  rw [second, ht, ← add_assoc, ← add_assoc]
  grind only

/-- Off the diagonal, translation of the first coordinate embeds a fibre
in the exceptional set from the second difference bound. -/
private theorem small_fibre {g : V n → F}
    (h : SmallRadical g) {L : V n →ₗ[F] V n →ₗ[F] F}
    {a b : V n → F} {P Q : V n → V n}
    (hm : ∀ x y, g (x + y) + L x y = a x + b y + (x ⬝ᵥ Q y + P x ⬝ᵥ y))
    (i : V n × V n) (hi : i.1 ≠ i.2) :
    (Finset.univ.filter fun j => freq Q i = freq Q j).card ≤ 16 := by
  obtain ⟨B, hB, _, hv⟩ := h (i.1 + i.2) (mt (vzero _ _).mp hi)
  refine le_trans (Finset.card_le_card_of_injOn (fun j => i.1 + j.1) ?_ ?_) hB
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    by_contra hn
    obtain ⟨v, hflip⟩ := hv (i.1 + j.1) hn
    exact hflip 0 ((constant_second hm he _).trans (constant_second hm he _).symm)
  · intro j hj k hk hjk
    have ha : j.1 = k.1 := add_left_cancel hjk
    have hb := (blocks (Finset.mem_filter.mp hj).2).2.symm.trans
      (blocks (Finset.mem_filter.mp hk).2).2
    rw [ha] at hb
    exact Prod.ext ha (add_left_cancel hb)

/-- Count diagonal pairs separately. Outside the diagonal, exchange the two
pairs to charge their product to the sum of their squared weights. -/
private theorem energy_bound (Q : V n → V n)
    (hb : ∀ i : V n × V n, i.1 ≠ i.2 →
      (Finset.univ.filter fun j => freq Q i = freq Q j).card ≤ 16)
    (w : V n × V n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, ∑ j, if freq Q i = freq Q j then w i * w j else 0) ≤
      (∑ y, w (y, y)) ^ 2 + 16 * ∑ i, w i ^ 2 := by
  let u := fun i : V n × V n => if i.1 = i.2 then w i else 0
  let C := fun i j : V n × V n => if freq Q i = freq Q j then w i * w j else 0
  let D := fun i j : V n × V n =>
    if i.1 = i.2 then 0 else if freq Q i = freq Q j then w i ^ 2 else 0
  have hu : ∑ i, u i = ∑ y, w (y, y) := by simp [Fintype.sum_prod_type, u]
  have hn (i) : 0 ≤ u i := by unfold u; split <;> [exact hw i; exact le_rfl]
  have hd (i j) : 0 ≤ D i j := by unfold D; split_ifs <;> positivity
  have bound : (∑ i, ∑ j, D i j) ≤ 16 * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.1 = i.2
    · simp only [D, ite_eq_left hi, Finset.sum_const_zero]
      positivity
    simp only [D, ite_eq_right hi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb i hi) (sq_nonneg _)
  have cell (i j) : 2 * C i j ≤ 2 * (u i * u j) + D i j + D j i := by
    by_cases he : freq Q i = freq Q j
    · have iff : i.1 = i.2 ↔ j.1 = j.2 := by
        rw [← vzero, ← vzero j.1 j.2, (blocks he).2]
      by_cases hi : i.1 = i.2
      · simp only [C, D, u, ite_eq_left he, ite_eq_left hi, ite_eq_left (iff.mp hi), add_zero]
        exact le_rfl
      · have hj := mt iff.mpr hi
        simp only [C, D, u, ite_eq_right hi, ite_eq_right hj, ite_eq_left he, ite_eq_left he.symm]
        nlinarith only [sq_nonneg (w i - w j)]
    · rw [show C i j = 0 from ite_eq_right he, mul_zero]
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (hn _) (hn _))) (hd _ _)) (hd _ _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => cell i j
  have hswap : (∑ i, ∑ j, D j i) = ∑ i, ∑ j, D i j := Finset.sum_comm
  have hdiag : (∑ i, ∑ j, u i * u j) = (∑ y, w (y, y)) ^ 2 := by
    rw [← Finset.sum_mul_sum, hu, sq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hswap] at h
  rw [← Finset.sum_mul, hu] at h
  change (∑ i, ∑ j, C i j) ≤ _
  linarith only [h, bound, hdiag]

/-- The diagonal costs one squared collision mass. All nonzero differences
combined cost at most sixteen more. -/
theorem pair_energy {n : ℕ} {g : V n → F}
    (h : SmallRadical g) {L : V n →ₗ[F] V n →ₗ[F] F}
    {a b : V n → F} {P Q : V n → V n}
    (hm : ∀ x y, g (x + y) + L x y = a x + b y + (x ⬝ᵥ Q y + P x ⬝ᵥ y))
    (q : Law n) :
    let Z := fun i : V n × V n =>
      Fin.append (Q i.1) i.1 + Fin.append (Q i.2) i.2
    let w := fun i : V n × V n => q.mass i.1 * q.mass i.2
    (∑ i, ∑ j, if Z i = Z j then w i * w j else 0) ≤ 17 * (∑ y, q.mass y ^ 2) ^ 2 := by
  intro Z w
  have hw (i) : 0 ≤ w i := mul_nonneg (q.nonneg _) (q.nonneg _)
  have hdiag : (∑ y, w (y, y)) = ∑ y, q.mass y ^ 2 := by simp only [w, sq]
  have hs : (∑ i, w i ^ 2) = (∑ y, q.mass y ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, pow_two (∑ y, q.mass y ^ 2), Finset.sum_mul_sum]
    simp only [w, mul_pow]
  refine (energy_bound Q (small_fibre h hm) w hw).trans ?_
  rw [hs, hdiag]
  exact le_of_eq (by ring)

end PolynomialSums.Seventh
