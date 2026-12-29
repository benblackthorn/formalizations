module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/- No RF definitions are imported or asserted to coincide. All frequencies and sites are in the
same ZMod n. -/

open scoped BigOperators

namespace CyclicLocalizationFragment.Labelled
noncomputable section

variable {n : ℕ} [NeZero n] {q : ℂ}

/-- Root power for the product of the two cyclic residues. -/
@[expose] def wave (q : ℂ) (c i : ZMod n) : ℂ := q ^ (c * i).val

omit [NeZero n] in
private theorem mod_pow (hq : IsPrimitiveRoot q n) (a : ℕ) :
    q ^ (a : ZMod n).val = q ^ a := by
  rw [ZMod.val_natCast]
  conv_rhs =>
    rw [← Nat.mod_add_div a n, pow_add, pow_mul, hq.pow_eq_one, one_pow, mul_one]

private theorem wave_add (hq : IsPrimitiveRoot q n) (c i j : ZMod n) :
    wave q c (i + j) = wave q c i * wave q c j := by
  unfold wave
  rw [mul_add, ← pow_add, ← mod_pow hq ((c * i).val + (c * j).val)]
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private theorem wave_sum (hq : IsPrimitiveRoot q n) (k : ZMod n) :
    (∑ c : ZMod n, wave q c k) = if k = 0 then (n : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, wave, ZMod.card, nsmul_eq_mul]
  rw [ite_eq_right hk]
  have hn : wave q k 1 - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    unfold wave at he
    rw [mul_one] at he
    obtain ⟨m, hm⟩ := hq.dvd_of_pow_eq_one k.val he
    apply hk
    calc
      k = (k.val : ZMod n) := (ZMod.natCast_zmod_val k).symm
      _ = 0 := by rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hs : wave q k 1 * (∑ c : ZMod n, wave q k c) =
      ∑ c : ZMod n, wave q k c := by
    rw [Finset.mul_sum]
    simp only [← wave_add hq]
    exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod n)) (wave q k)
  have hz : (wave q k 1 - 1) * (∑ c : ZMod n, wave q k c) = 0 := by
    rw [sub_mul, one_mul, hs, sub_self]
  calc
    _ = ∑ c : ZMod n, wave q k c := by
      apply Finset.sum_congr rfl
      intro c _
      unfold wave
      rw [mul_comm c k]
    _ = 0 := (mul_eq_zero.mp hz).resolve_left hn

/-- Character value transported to the coefficient algebra. -/
@[expose] def ch (R : Type*) [CommRing R] [Algebra ℂ R] (q : ℂ) (c i : ZMod n) : R :=
  algebraMap ℂ R (wave q c i)

variable {R : Type*} [CommRing R] [Algebra ℂ R]

private theorem ch_add (hq : IsPrimitiveRoot q n) (c i j : ZMod n) :
    ch R q c (i + j) = ch R q c i * ch R q c j := by
  simp only [ch, wave_add hq, map_mul]

private theorem ch_sum (hq : IsPrimitiveRoot q n) (k : ZMod n) :
    (∑ c : ZMod n, ch R q c k) = if k = 0 then (n : R) else 0 := by
  unfold ch
  rw [← map_sum, wave_sum hq]
  split <;> simp

/-- A redundant ZERO, not a new equation at the omitted label 0. -/
@[expose] def dephase (f : ZMod n → R) (i : ZMod n) := if i = 0 then 0 else f i

omit [Algebra ℂ R] in
private theorem split_zero (v f : ZMod n → R) :
    (∑ k, v k * f k) = v 0 * f 0 + ∑ k, v k * dephase f k := by
  calc
    _ = ∑ k, ((if k = 0 then v 0 * f 0 else 0) + v k * dephase f k) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = 0 <;> simp [dephase, hk]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Cyclic bilinear lag sum with the shift on the first word. -/
@[expose] def lag (x y : ZMod n → R) (k : ZMod n) := ∑ j, x (k + j) * y j
/-- Character sum over the original indices. -/
@[expose] def forward (q : ℂ) (x : ZMod n → R) (c : ZMod n) := ∑ i, ch R q c i * x i
/-- Character sum with negated time indices. -/
@[expose] def backward (q : ℂ) (y : ZMod n → R) (c : ZMod n) := ∑ j, ch R q c (-j) * y j
/-- Character synthesis of the frequency entries minus the reciprocal coordinate. -/
@[expose] def deriv (q : ℂ) (y t : ZMod n → R) (i : ZMod n) :=
  (∑ c, ch R q c i * t c) - y i

private theorem convolution (hq : IsPrimitiveRoot q n)
    (x y : ZMod n → R) (c : ZMod n) :
    (∑ k, ch R q c k * lag x y k) = forward q x c * backward q y c := by
  unfold lag
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold backward
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ k, (ch R q c (k + j) * x (k + j)) * (ch R q c (-j) * y j) := by
      apply Finset.sum_congr rfl
      intro k _
      have he : ch R q c (k + j) * ch R q c (-j) = ch R q c k := by
        rw [← ch_add hq]; simp
      rw [← he]
      ring
    _ = _ := by
      rw [← Finset.sum_mul]
      exact congrArg (fun z => z * (ch R q c (-j) * y j))
        (Equiv.sum_comp (Equiv.addRight j) (fun i => ch R q c i * x i))

/-- In the original Laurent algebra: the frequency product becomes n
    modulo the nonzero lags. -/
theorem hA (hq : IsPrimitiveRoot q n) (x y : ZMod n → R)
    (hxy : ∀ i, x i * y i = 1) (c : ZMod n) :
    forward q x c * backward q y c - (n : R) =
      ∑ k, ch R q c k * dephase (lag x y) k := by
  have h := convolution hq x y c
  have hc : ch R q c 0 = 1 := by simp [ch, wave]
  have h0 : lag x y 0 = (n : R) := by simp [lag, hxy, ZMod.card, nsmul_eq_mul]
  rw [split_zero, hc, one_mul, h0] at h
  rw [← h]
  ring

/-- Defect of multiplicativity at a pair of indices. -/
def mCoeff (x : ZMod n → R) (k i : ZMod n) := x k * x i - x (k + i)

private theorem shift (hq : IsPrimitiveRoot q n)
    (x : ZMod n → R) (k c : ZMod n) :
    (∑ i, x (k + i) * ch R q c i) = ch R q c (-k) * forward q x c := by
  calc
    _ = ∑ i, ch R q c (-k) * (ch R q c (k + i) * x (k + i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ← ch_add hq]
      simp [mul_comm]
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (fun z => ch R q c (-k) * z)
        (Equiv.sum_comp (Equiv.addLeft k) (fun i => ch R q c i * x i))

private theorem move_char (hq : IsPrimitiveRoot q n)
    (x : ZMod n → R) (k c : ZMod n) :
    (∑ i, mCoeff x k i * ch R q c i) =
      (x k - ch R q c (-k)) * forward q x c := by
  calc
    _ = ∑ i, (x k * (ch R q c i * x i) - x (k + i) * ch R q c i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold mCoeff
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, shift hq, sub_mul]; rfl

/-- Forward inclusion. The i=0 term vanishes by x₀=1, not by silently
    imposing a derivative along the removed coordinate. -/
theorem hM (hq : IsPrimitiveRoot q n) (x y t : ZMod n → R)
    (hx : x 0 = 1) (hxy : ∀ i, x i * y i = 1)
    (ht : ∀ c, forward q x c * t c = 1) (k : ZMod n) :
    dephase (lag x y) k = ∑ i, mCoeff x k i * dephase (deriv q y t) i := by
  by_cases hk : k = 0
  · simp [hk, dephase, mCoeff, hx]
  have hd : (∑ i, mCoeff x k i * (∑ c, ch R q c i * t c)) = (n : R) * x k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ c, (x k - ch R q c (-k)) := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, move_char hq, mul_assoc, ht, mul_one]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ch_sum hq]
        simp [hk, ZMod.card, nsmul_eq_mul]
  have hy : (∑ i, mCoeff x k i * y i) = (n : R) * x k - lag x y k := by
    calc
      _ = ∑ i, (x k * (x i * y i) - x (k + i) * y i) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold mCoeff
        ring
      _ = _ := by simp [Finset.sum_sub_distrib, hxy, lag, ZMod.card, nsmul_eq_mul]
  have h : (∑ i, mCoeff x k i * deriv q y t i) = lag x y k := by
    simp only [deriv, mul_sub, Finset.sum_sub_distrib]
    rw [hd, hy]
    ring
  have h0 : mCoeff x k 0 = 0 := by simp [mCoeff, hx]
  rw [split_zero, h0, zero_mul, zero_add] at h
  rw [dephase, ite_eq_right hk]
  exact h.symm

private theorem inversion (hq : IsPrimitiveRoot q n)
    (y : ZMod n → R) (i : ZMod n) :
    (∑ c, ch R q c i * backward q y c) = (n : R) * y i := by
  simp only [backward, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : ZMod n, if j = i then (n : R) * y i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [← mul_assoc, ← ch_add hq]
      rw [← Finset.sum_mul, ch_sum hq, ← sub_eq_add_neg]
      by_cases hij : i = j
      · subst j
        simp
      · simp [sub_ne_zero.mpr hij, Ne.symm hij]
    _ = _ := by simp

/-- The two character factors multiply to q^((i+k)c), not q^((i-k)c). -/
def back (q : ℂ) (ν : R) (t : ZMod n → R) (i k : ZMod n) :=
  if i = 0 then 0 else
    -ν * ∑ c, (ch R q c i * t c) * ch R q c k

theorem hB (hq : IsPrimitiveRoot q n) (x y t : ZMod n → R)
    (hxy : ∀ i, x i * y i = 1) (ht : ∀ c, forward q x c * t c = 1)
    (ν : R) (hn : (n : R) * ν = 1) (i : ZMod n) :
    dephase (deriv q y t) i =
      ∑ k, back q ν t i k * dephase (lag x y) k := by
  by_cases hi : i = 0
  · simp [hi, dephase, back]
  have he :
      (∑ k, (∑ c, (ch R q c i * t c) * ch R q c k) * dephase (lag x y) k) =
        (n : R) * y i - (n : R) * ∑ c, ch R q c i * t c := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ c, (ch R q c i * backward q y c - (n : R) * (ch R q c i * t c)) := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← hA hq x y hxy c]
        have htc : t c * forward q x c = 1 := (mul_comm _ _).trans (ht c)
        rw [mul_sub (t c), ← mul_assoc (t c), htc]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, inversion hq, ← Finset.mul_sum]
  rw [dephase, ite_eq_right hi]
  calc
    deriv q y t i = ((n : R) * ν) * ((∑ c, ch R q c i * t c) - y i) := by
      rw [hn, one_mul]; rfl
    _ = -ν * (∑ k, (∑ c, (ch R q c i * t c) * ch R q c k) * dephase (lag x y) k) := by
      rw [he]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [back, ite_eq_right hi, mul_assoc]

section Localization
variable {S : Type*} [CommRing S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]

end Localization
end
end CyclicLocalizationFragment.Labelled
