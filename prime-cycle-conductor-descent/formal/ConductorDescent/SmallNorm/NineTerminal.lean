module

public import ConductorDescent.SmallNorm.NineFifteenthFrames
import ConductorDescent.SmallNorm.LagWeights
import ConductorDescent.SmallNorm.LagProduct

/-!
# The last six numberings on nine sites

One lag per numbering suffices. Every weight is at most eighteen.
For the two closest bounds, a sum of 144 would leave a deficit of
eighteen from the maximum over nine letters. Since each individual
deficit is zero or at least twelve, precisely one letter would
have weight zero. This forces it outside the base, contrary to
the product of the nine letters being one.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Nine

open Boundary Finset

universe u

private def table : Fin 6 → ℕ :=
  ![(0x921861867a9286186192a0248618619c09e186186402a921861852 +
     0x876864aaa921da1867aa787686192aaa4da18619ea9f6861864aaa * 2 ^ 216 +
     0x2a9e1861864aaa921861da7aa786187692aaa4861da19ea9e1 * 2 ^ 432),
    (0xda1867aa787686192aaa4da18619ea9f6861864aaa921861867a92 +
     0x864aaa921861da7aa786187692aaa4861da19ea9e1876864aaa921 * 2 ^ 216 +
     0x21861864a80921861867027861861900aa48618614aa9e1861 * 2 ^ 432),
    (0xda18619a5a98aa39a1961aa18618669409aa8e6865da386186199e +
     0x8d8865863861da19a5aa6aaa9a19618e1da186696a9808e6865863 * 2 ^ 216 +
     0x2a9aa8e685e863861861625aa6aa39b69618e1861da696a9aa * 2 ^ 432),
    (0xda1861aa7aa4aa19219e1da186186a9c092a864867da1861861a92 +
     0x864867861861da1aa7aa4ab69219e1861da186a9ea900864867861 * 2 ^ 216 +
     0x2a92a864852861861861027aa4aa19369e1861861daa9ea92a * 2 ^ 432),
    (0xda18619a5a98aa39a1961aa18618669409aa8e6865da386186199e +
     0x8d8865863861da19a5aa6aaa9a19618e1da186696a9808e6865863 * 2 ^ 216 +
     0x2a9aa8e685e863861861625aa6aa39b69618e1861da696a9aa * 2 ^ 432),
    (0xdaa867867876861921aa4021aa19e19f686186486a92a86a867852 +
     0x86486a92a86ada7867861876921aa4aa10219e19e187686486a92a * 2 ^ 216 +
     0x2186186484092a86a867da7861861936aa4aa1aa14a19e1861 * 2 ^ 432)]

private def weight (j : Fin 6) (i : ℕ) : ℤ :=
  (((table j >>> (6 * i)) % 64 : ℕ) : ℤ) - 36

private def step : Fin 6 → ℕ := ![1, 1, 1, 1, 2, 1]

private def next : Fin 6 → Fin 9 → Fin 9 :=
  ![![4, 0, 6, 8, 5, 3, 1, 2, 7],
    ![4, 6, 7, 0, 5, 1, 2, 8, 3],
    ![4, 3, 0, 2, 7, 1, 5, 8, 6],
    ![4, 0, 7, 2, 3, 8, 1, 5, 6],
    ![1, 3, 5, 2, 7, 4, 0, 8, 6],
    ![4, 7, 1, 6, 8, 0, 2, 5, 3]]

private theorem verified : ∀ j,
    IntegralTest (weight j) ∧ Shift (times j) (next j) (step j) ∧
    (∀ i : Fin 105, weight j i.val ≤ 18) ∧
    (lagScore (weight j) (Fifteenth.freeFive 14) (next j) < -162 ∨
      lagScore (weight j) (Fifteenth.freeFive 14) (next j) = -144 ∧
      ∀ i : Fin 105, weight j i.val ≠ 0 ∧ (weight j i.val = 18 ∨ weight j i.val ≤ 6)) := by
  unfold IntegralTest Shift
  decide +kernel

variable {G : Type u} [Fintype G] {k : ℕ} {ξ : ℂ}

private theorem deficit (size : Fintype.card G = 9)
    {L : G → ℂ} {f : ℂ → ℤ} (prod : ∏ i, L i = 1) (sum : ∑ i, f (L i) = 144)
    (base : ∀ z : ℂ, (f z ≠ 0 ↔ z ^ 105 = 1) ∧ (f z = 18 ∨ f z ≤ 6)) : False := by
  classical
  let d := fun i => 18 - f (L i)
  have total : ∑ i, d i = 18 := by
    rw [show (∑ i, d i) = (∑ _i : G, (18 : ℤ)) - ∑ i, f (L i) from sum_sub_distrib _ _,
      sum, sum_const, card_univ, size]
    decide
  have bound (i) : d i = 0 ∨ 12 ≤ d i := by
    unfold d
    have := (base (L i)).2
    omega
  obtain ⟨i, hi, ne⟩ := exists_ne_zero_of_sum_ne_zero (total.trans_ne (by decide))
  have other (j) (_ : j ∈ univ) (diff : j ≠ i) : d j = 0 := by
    have le := sum_le_univ_sum_of_nonneg (s := {j, i}) (f := d) (fun x => by
      have := bound x
      omega)
    rw [sum_pair diff, total] at le
    have := bound i
    have := bound j
    omega
  have inside : (L i) ^ 105 = 1 := by
    have e : (∏ j, L j ^ 105) = L i ^ 105 := by
      apply prod_eq_single i _ (fun h => (h hi).elim)
      intro j hj diff
      apply (base _).1.mp
      have z := other j hj diff
      unfold d at z
      omega
    rw [← e, prod_pow, prod, one_pow]
  rw [sum_eq_single i other (fun h => (h hi).elim)] at total
  unfold d at total
  have := (base _).1.mpr inside
  omega

variable [CommGroup G] {A B : G → ℂ} {t : Fin 9 ≃ G}

theorem terminal (ho : Odd k) (size : Fintype.card G = 9)
    (pair : (A, B) ∈ legendrePairs k G) (left : (powerImage 105 (rowBag A)).card ≤ 3)
    (h : IsPrimitiveRoot ξ 105) (word : ∀ i, B (t i) = ξ ^ Fifteenth.freeFive 14 i)
    (sys : Equations fifteen (Fifteenth.freeFive 14) t) : False := by
  obtain ⟨x, num, j, hj⟩ := fiveFourteen_limit sys
  obtain ⟨test, shift, bound, scores⟩ := verified j
  have lim : ∀ i, Fifteenth.freeFive 14 i < 105 := by decide
  rw [show times j = (fun i => (x i).val) from (funext hj).symm] at shift
  let g := (t 4 / t 0) ^ step j
  let L := fun y => A y * star (A (y * g))
  let f := value ξ (weight j)
  have eq : (∑ i, f (L i)) + lagScore (weight j) (Fifteenth.freeFive 14) (next j) = 0 :=
    weighted_lag ho pair left h word lim num shift test
  rcases scores with high | ⟨lo, val⟩
  · have cap (i) : f (L i) ≤ 18 := by
      by_cases hit : L i ^ 105 = 1
      · obtain ⟨m, hm, e⟩ := h.eq_pow_of_pow_eq_one hit
        unfold f
        rw [← e, value_power h, Nat.mod_eq_of_lt hm]
        exact bound ⟨_, hm⟩
      exact le_trans ((test.weight h).1 _ hit).le (by decide)
    have upper := sum_le_sum (s := univ) (fun i _ => cap i)
    rw [sum_const, card_univ, size] at upper
    norm_num at upper
    omega
  apply deficit size (L := L) (f := f) (row_product ho.pos pair.1 g) (by omega)
  intro z
  by_cases hit : z ^ 105 = 1
  · obtain ⟨m, hm, e⟩ := h.eq_pow_of_pow_eq_one hit
    have e' : f z = weight j m := by
      unfold f
      rw [← e, value_power h, Nat.mod_eq_of_lt hm]
    rw [e']
    exact ⟨iff_of_true (val ⟨_, hm⟩).1 hit, (val ⟨_, hm⟩).2⟩
  have out : f z = 0 := (test.weight h).1 _ hit
  simp [out, hit]

end ConductorDescent.SmallNorm.Time.Nine
