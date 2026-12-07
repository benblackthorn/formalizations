/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Sharpness.GramCore
import HadamardCount.GramMatrix.HadamardMatrix
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Many sign matrices with one Gram for Proposition 4.1(1)

The pigeonhole step of the proof of Proposition 4.1(1). A second-moment count shows that
at least half of the `r × m` sign matrices have Gram entries above the diagonal whose
squares sum to at most twice their mean `m r(r - 1)/2`. For `m ≥ 1`, a Gaussian weight
bounds the number of such patterns by `(e² · 6m^(2/3))^(r(r - 1)/2)`. Thus at least
`2^(rm) / (2 (e² · 6m^(2/3))^(r(r - 1)/2))` sign matrices share a Gram matrix `G₀`
(`exists_sign_gram_realizations`).
-/

public section

namespace HadamardCount.Sharpness

open Matrix
open PartialHadamard (extensionSign matrixOfWords matrixOfWords_apply matrixOfWords_injective)
open scoped BigOperators

private theorem extensionSign_not (b : Bool) : extensionSign (!b) = -extensionSign b := by
  cases b <;> simp [extensionSign]

private abbrev BoolMat (r m : ℕ) := Fin r → Fin m → Bool

private theorem card_boolMat (r m : ℕ) : Fintype.card (BoolMat r m) = 2 ^ (r * m) := by
  change Fintype.card (Fin r → Fin m → Bool) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- The involution changing only one specified matrix entry. -/
private def flip {r m : ℕ} (i : Fin r) (k : Fin m) (A : BoolMat r m) : BoolMat r m :=
  Matrix.of fun a b => if a = i ∧ b = k then !(A a b) else A a b

private def flipEquiv {r m : ℕ} (i : Fin r) (k : Fin m) : BoolMat r m ≃ BoolMat r m :=
  Function.Involutive.toPerm (f := flip i k) (by
    intro A
    ext a b
    by_cases h : a = i ∧ b = k <;> simp [flip, h])

private def sprod {r m : ℕ} (A : BoolMat r m) (i j : Fin r) (k : Fin m) : ℤ :=
  extensionSign (A i k) * extensionSign (A j k)

private theorem signedProducts_sum {r m : ℕ} (i j : Fin r) (hij : i ≠ j) (k l : Fin m) :
    (∑ A : BoolMat r m, sprod A i j k * sprod A i j l) =
      if k = l then (2 : ℤ) ^ (r * m) else 0 := by
  classical
  by_cases hkl : k = l
  · subst l
    have h1 (A : BoolMat r m) : sprod A i j k * sprod A i j k = 1 := by
      rw [sprod, mul_mul_mul_comm, PartialHadamard.extensionSign_mul_self,
        PartialHadamard.extensionSign_mul_self, mul_one]
    rw [ite_eq_left rfl]
    simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact_mod_cast card_boolMat r m
  · rw [ite_eq_right hkl]
    let f : BoolMat r m → ℤ := fun A => sprod A i j k * sprod A i j l
    have hflip (A : BoolMat r m) : f (flipEquiv i k A) = - f A := by
      change sprod (flip i k A) i j k * sprod (flip i k A) i j l = - f A
      have hlk : l ≠ k := fun h => hkl h.symm
      simp [f, sprod, flip, extensionSign_not, hij.symm, hlk]
    have heq := Equiv.sum_comp (flipEquiv i k) f
    simp_rw [hflip] at heq
    rw [Finset.sum_neg_distrib] at heq
    change ∑ A : BoolMat r m, f A = 0
    omega

private def signScore {r m : ℕ} (A : BoolMat r m) : ℤ :=
  ∑ p : OffDiagonal r, gramData (matrixOfWords A) p ^ 2

private theorem gramData_second_moment {r m : ℕ} (p : OffDiagonal r) :
    (∑ A : BoolMat r m, gramData (matrixOfWords A) p ^ 2) =
      (2 : ℤ) ^ (r * m) * m := by
  classical
  let i := p.1.1
  let j := p.1.2
  have hij : i ≠ j := ne_of_lt p.2
  calc
    _ = ∑ A : BoolMat r m, ∑ k : Fin m, ∑ l : Fin m,
        sprod A i j k * sprod A i j l := by
          apply Finset.sum_congr rfl
          intro A _
          change rowGram (matrixOfWords A) i j ^ 2 = _
          simp only [rowGram_apply, matrixOfWords_apply, sq, Finset.sum_mul_sum, sprod]
    _ = ∑ k : Fin m, ∑ l : Fin m, ∑ A : BoolMat r m,
        sprod A i j k * sprod A i j l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
    _ = _ := by
          simp [signedProducts_sum i j hij, mul_comm]

private theorem signScore_sum (r m : ℕ) :
    (∑ A : BoolMat r m, signScore A) =
      (2 : ℤ) ^ (r * m) * (Fintype.card (OffDiagonal r) * m) := by
  classical
  unfold signScore
  rw [Finset.sum_comm]
  simp only [gramData_second_moment, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  ring

private noncomputable def smallScoreSigns (r m : ℕ) : Finset (BoolMat r m) := by
  classical
  exact Finset.univ.filter
    (fun A => signScore A ≤ 2 * ((Fintype.card (OffDiagonal r) : ℤ) * m))

private theorem twice_card_smallScoreSigns (r m : ℕ) :
    2 ^ (r * m) ≤ 2 * (smallScoreSigns r m).card := by
  classical
  let u : Finset (BoolMat r m) := Finset.univ
  let K : ℤ := (Fintype.card (OffDiagonal r) : ℤ) * m
  let bad := u.filter fun A => ¬ signScore A ≤ 2 * K
  have hp : 0 ≤ K := by positivity
  have hsize : u.card = 2 ^ (r * m) := by
    simpa only [u, Finset.card_univ] using card_boolMat r m
  have hpart : (smallScoreSigns r m).card + bad.card = u.card := by
    simpa [smallScoreSigns, bad, K, u] using
      (Finset.card_filter_add_card_filter_not (s := u) (p := fun A => signScore A ≤ 2 * K))
  have hbad : (bad.card : ℤ) * (2 * K + 1) ≤ (u.card : ℤ) * K := by
    calc
      _ = ∑ _ ∈ bad, (2 * K + 1) := by simp
      _ ≤ ∑ A ∈ bad, signScore A := by
        refine Finset.sum_le_sum fun A hA => ?_
        have hn := (Finset.mem_filter.mp hA).2
        omega
      _ ≤ ∑ A ∈ u, signScore A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun A _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by
        rw [hsize]
        simpa only [u, K, Nat.cast_pow, Nat.cast_ofNat] using signScore_sum r m
  have hbad' : 2 * bad.card ≤ u.card := by
    by_contra! hn
    have hn' : (u.card : ℤ) ≤ 2 * (bad.card : ℤ) := by exact_mod_cast hn.le
    have hpos : (0 : ℤ) < bad.card := by exact_mod_cast (by omega : 0 < bad.card)
    nlinarith [mul_le_mul_of_nonneg_right hn' hp]
  omega

private theorem gramData_mem_box {r m : ℕ} (A : BoolMat r m) (p : OffDiagonal r) :
    gramData (matrixOfWords A) p ∈ Finset.Icc (-(m : ℤ)) m := by
  classical
  change rowGram (matrixOfWords A) p.1.1 p.1.2 ∈ _
  rw [rowGram_apply, Finset.mem_Icc]
  simp only [matrixOfWords_apply]
  constructor
  · calc
      -(m : ℤ) = ∑ _ : Fin m, (-1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        cases A p.1.1 k <;> cases A p.1.2 k <;> simp [extensionSign]
  · calc
      _ ≤ ∑ _ : Fin m, (1 : ℤ) := Finset.sum_le_sum fun k _ => by
        cases A p.1.1 k <;> cases A p.1.2 k <;> simp [extensionSign]
      _ = (m : ℤ) := by simp

/-- For `m ≥ 1` and `u = m^(1/3)`, the sum of `exp(-j² / m)` over the integers `j` with
`|j| ≤ m` is at most `6u²`. -/
theorem int_gaussian_partition_le (m : ℕ) (hm : 1 ≤ m) {u : ℝ}
    (hu : 0 < u) (hu3 : u ^ 3 = m) :
    (∑ j ∈ Finset.Icc (-(m : ℤ)) m, Real.exp (-((j : ℝ) ^ 2 / m))) ≤ 6 * u ^ 2 := by
  classical
  have hu1 : 1 ≤ u := by
    by_contra! h
    have hc : u ^ 3 < (1 : ℝ) ^ 3 := pow_lt_pow_left₀ h hu.le (by decide)
    rw [hu3] at hc
    norm_num at hc
    have hmc : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let L := ⌊u ^ 2⌋₊
  let s := Finset.Icc (-(m : ℤ)) m
  let t := Finset.Icc (-(L : ℤ)) L
  have hsmall : ((s.filter fun j => j ∈ t).card : ℝ) ≤ 3 * u ^ 2 := by
    have hc : (s.filter fun j => j ∈ t).card ≤ t.card :=
      Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2
    have ht : (t.card : ℝ) = 2 * (L : ℝ) + 1 := by
      rw [show t.card = 2 * L + 1 from card_intInterval L]
      push_cast
      rfl
    have hL : (L : ℝ) ≤ u ^ 2 := Nat.floor_le (sq_nonneg _)
    have hcast : ((s.filter fun j => j ∈ t).card : ℝ) ≤ t.card := by exact_mod_cast hc
    nlinarith [sq_nonneg (u - 1)]
  have hs : (s.card : ℝ) / u ≤ 3 * u ^ 2 := by
    have hsz : (s.card : ℝ) = 2 * (m : ℝ) + 1 := by
      rw [show s.card = 2 * m + 1 from card_intInterval m]
      push_cast
      rfl
    apply (div_le_iff₀ hu).2
    rw [hsz, ← hu3]
    nlinarith [show 1 ≤ u ^ 3 by rw [hu3]; exact_mod_cast hm]
  have hpoint (j : ℤ) : Real.exp (-((j : ℝ) ^ 2 / m)) ≤
      (if j ∈ t then 1 else 0) + 1 / u := by
    by_cases hj : j ∈ t
    · rw [ite_eq_left hj]
      have he : Real.exp (-((j : ℝ) ^ 2 / m)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      linarith [show 0 ≤ 1 / u by positivity]
    · rw [ite_eq_right hj, zero_add, Real.exp_neg]
      have hn : L < j.natAbs := by
        have hnot : ¬ (-(L : ℤ) ≤ j ∧ j ≤ L) := by simpa [t] using hj
        omega
      have ha : u ^ 2 ≤ |(j : ℝ)| := by
        have hlt : u ^ 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
        have hn' : (L : ℝ) + 1 ≤ (j.natAbs : ℝ) := by
          exact_mod_cast (show L + 1 ≤ j.natAbs from hn)
        exact (hlt.trans_le (hn'.trans_eq ((Nat.cast_natAbs j).trans (Int.cast_abs :
          ((|j| : ℤ) : ℝ) = |(j : ℝ)|)))).le
      have hmP : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have ham : u ≤ (j : ℝ) ^ 2 / m := by
        apply (le_div_iff₀ hmP).2
        rw [← hu3]
        have hsq := pow_le_pow_left₀ (sq_nonneg u) ha 2
        rw [sq_abs] at hsq
        nlinarith
      rw [← one_div]
      apply one_div_le_one_div_of_le hu
      linarith [Real.add_one_le_exp ((j : ℝ) ^ 2 / m)]
  calc
    _ ≤ ∑ j ∈ s, ((if j ∈ t then 1 else 0) + 1 / u) := Finset.sum_le_sum fun j _ => hpoint j
    _ = ((s.filter fun j => j ∈ t).card : ℝ) + (s.card : ℝ) / u := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [div_eq_mul_inv]
    _ ≤ _ := by linarith

private def gramDataNormSq {r : ℕ} (g : OffDiagonal r → ℤ) : ℤ :=
  ∑ p, g p ^ 2

private theorem card_gramData_image_le {r m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u)
    (hu3 : u ^ 3 = m) :
    (((smallScoreSigns r m).image (fun A => gramData (matrixOfWords A))).card : ℝ) ≤
      (Real.exp 2 * (6 * u ^ 2)) ^ Fintype.card (OffDiagonal r) := by
  classical
  let k := Fintype.card (OffDiagonal r)
  let G := (smallScoreSigns r m).image (fun A => gramData (matrixOfWords A))
  let box := Finset.Icc (-(m : ℤ)) m
  let L := Fintype.piFinset (fun _ : OffDiagonal r => box)
  let weight : ℤ → ℝ := fun j => Real.exp (-((j : ℝ) ^ 2 / m))
  have hsub : G ⊆ L := by
    intro g hg
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hg
    exact Fintype.mem_piFinset.mpr fun p => gramData_mem_box A p
  have hmin (g : OffDiagonal r → ℤ) (hg : g ∈ G) :
      Real.exp (-(2 * (k : ℝ))) ≤ ∏ p, weight (g p) := by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hg
    have hh : signScore A ≤ 2 * ((Fintype.card (OffDiagonal r) : ℤ) * m) := by
      simpa [smallScoreSigns] using hA
    have hh' : (gramDataNormSq (gramData (matrixOfWords A)) : ℝ) ≤ 2 * ((k : ℝ) * m) := by
      dsimp [gramDataNormSq, k]
      exact_mod_cast hh
    have hmP : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    simp only [weight, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    simp_rw [← neg_div, ← Finset.sum_div, Finset.sum_neg_distrib]
    apply (le_div_iff₀ hmP).mpr
    unfold gramDataNormSq at hh'
    push_cast at hh'
    nlinarith only [hh']
  have hweight : (G.card : ℝ) * Real.exp (-(2 * (k : ℝ))) ≤ (6 * u ^ 2) ^ k := by
    calc
      _ = ∑ _ ∈ G, Real.exp (-(2 * (k : ℝ))) := by simp
      _ ≤ ∑ g ∈ G, ∏ p, weight (g p) := Finset.sum_le_sum hmin
      _ ≤ ∑ g ∈ L, ∏ p, weight (g p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ j ∈ box, weight j) ^ k := by
        rw [Finset.sum_prod_piFinset]
        simp [k]
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
        (int_gaussian_partition_le m hm hu hu3) _
  have hexp : Real.exp (-(2 * (k : ℝ))) * (Real.exp 2) ^ k = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hp := mul_le_mul_of_nonneg_right hweight (show 0 ≤ (Real.exp 2) ^ k by positivity)
  rw [mul_assoc, hexp, mul_one, ← mul_pow, mul_comm (6 * u ^ 2)] at hp
  exact hp

/-- For `m ≥ 1` and `u = m^(1/3)` there are an `r × r` matrix `G₀` and a nonempty set `S` of
`r × m` sign matrices with Gram `G₀` such that `2^(rm) ≤ 2|S| (e² · 6u²)^(r(r - 1)/2)`. -/
theorem exists_sign_gram_realizations {r m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u)
    (hu3 : u ^ 3 = m) :
    ∃ G₀ : Matrix (Fin r) (Fin r) ℤ, ∃ S : Finset (Matrix (Fin r) (Fin m) ℤ),
      S.Nonempty ∧ (∀ A ∈ S, IsSignMatrix r m A ∧ rowGram A = G₀) ∧
      (2 : ℝ) ^ (r * m) ≤
        2 * (S.card : ℝ) * (Real.exp 2 * (6 * u ^ 2)) ^ Fintype.card (OffDiagonal r) := by
  classical
  let good := smallScoreSigns r m
  let g : BoolMat r m → (OffDiagonal r → ℤ) := fun A => gramData (matrixOfWords A)
  have hne : good.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h := twice_card_smallScoreSigns r m
    change 2 ^ (r * m) ≤ 2 * good.card at h
    rw [he] at h
    simp at h
  obtain ⟨q, hq, hf⟩ := exists_card_le_card_image_mul_card_fiber good hne g
  obtain ⟨A₀, hA₀, hq₀⟩ := Finset.mem_image.mp hq
  let T := good.filter fun A => g A = q
  let S := T.map ⟨matrixOfWords, matrixOfWords_injective⟩
  have hT : A₀ ∈ T := Finset.mem_filter.mpr ⟨hA₀, hq₀⟩
  refine ⟨rowGram (matrixOfWords A₀), S, ⟨matrixOfWords A₀,
    Finset.mem_map.mpr ⟨A₀, hT, rfl⟩⟩,
    ?_, ?_⟩
  · intro A hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hA
    have hGram : g b = q := (Finset.mem_filter.mp hb).2
    constructor
    · intro i j
      change matrixOfWords b i j = 1 ∨ matrixOfWords b i j = -1
      rw [matrixOfWords_apply]
      cases b i j <;> simp [extensionSign]
    · apply rowGram_eq_of_gramData_eq _ (hGram.trans hq₀.symm)
      intro i
      have hn (B : BoolMat r m) : rowNormSq (matrixOfWords B i) = m := by
        unfold rowNormSq
        calc
          _ = ∑ _ : Fin m, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [matrixOfWords_apply]
            cases B i j <;> simp [extensionSign]
          _ = _ := by simp
      rw [hn, hn]
  · have h1 : (2 : ℝ) ^ (r * m) ≤ 2 * (good.card : ℝ) := by
      exact_mod_cast twice_card_smallScoreSigns r m
    have h2 : (good.card : ℝ) ≤ ((good.image g).card : ℝ) * (T.card : ℝ) := by
      exact_mod_cast hf
    have h3 :
        ((good.image g).card : ℝ) ≤ (Real.exp 2 * (6 * u ^ 2)) ^ Fintype.card (OffDiagonal r) :=
      card_gramData_image_le hm hu hu3
    rw [show S.card = T.card from Finset.card_map _]
    calc
      _ ≤ 2 * (good.card : ℝ) := h1
      _ ≤ 2 * (((good.image g).card : ℝ) * (T.card : ℝ)) := by gcongr
      _ = 2 * (T.card : ℝ) * ((good.image g).card : ℝ) := by ring
      _ ≤ _ := by gcongr

end HadamardCount.Sharpness
