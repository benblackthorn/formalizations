module

public import BHT10PrimeLump
public import BHT10PrimeRepeat

public section

/- The missing exponent makes every fibre zero, not just every difference
   of two fibres. Use its mass and the singleton at b = -j^2 separately. -/
noncomputable section

namespace BHT10.Rational

/-- A rational array on one pair of prime residue blocks. -/
abbrev SheetQ (p : ℕ) := ZMod p → ZMod p → ℚ

variable {p : ℕ} [Fact p.Prime]

/-- Pointwise difference between a row of the upper array and one of the lower array. -/
@[expose] def delta (A B : SheetQ p) (a b j : ZMod p) := A a j - B b j

/-- Every mixed row difference vanishes after collecting and weighting its exponent classes. -/
@[expose] def ready (A B : SheetQ p) : Prop :=
  ∀ a b, sumMark (lump (expo a b) (delta A B a b)) = 0

variable {A B : SheetQ p}

theorem mass_origin (h : ready A B) : ∑ j, delta A B 0 0 j = 0 := by
  have e := h 0 0
  rw [weighted] at e
  simp only [expo, zero_mul, sub_zero, Fourier.mark_zero, one_mul, ← map_sum] at e
  exact (algebraMap ℚ ℂ).injective (e.trans (map_zero _).symm)

theorem vanish (hp : 5 ≤ p) (h : ready A B) {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (x : ZMod p) :
    lump (expo a b) (delta A B a b) x = 0 :=
  at_hole _ _ (h a b) (repeated hp ha hb) x

theorem mass_pair (hp : 5 ≤ p) (h : ready A B) {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) : ∑ j, delta A B a b j = 0 := by
  rw [← mass (expo a b)]
  exact Finset.sum_eq_zero fun x _ => vanish hp h ha hb x

theorem on_top (h : ready A B) {a : ZMod p} (ha : a ≠ 0) (j : ZMod p) :
    delta A B a 0 j = delta A B a 0 0 :=
  at_perm _ _ (h a 0) (left_inj ha) j 0

theorem below (h : ready A B) {b : ZMod p} (hb : b ≠ 0) (j : ZMod p) :
    delta A B 0 b j = delta A B 0 b 0 :=
  at_perm _ _ (h 0 b) (right_inj hb) j 0

theorem opposite (hp : 5 ≤ p) (h : ready A B) {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (j : ZMod p) :
    delta A B a b j + delta A B 0 0 j = 0 := by
  let q := delta A B a 0 0 + delta A B 0 b 0
  have hy (i : ZMod p) : delta A B a b i + delta A B 0 0 i = q := by
    calc
      _ = delta A B a 0 i + delta A B 0 b i := by unfold delta; ring
      _ = q := congrArg₂ (· + ·) (on_top h ha i) (below h hb i)
  have z : (p : ℚ) * q = 0 := by
    calc
      _ = ∑ _i : ZMod p, q := by simp only [Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      _ = ∑ i, (delta A B a b i + delta A B 0 0 i) :=
        Finset.sum_congr rfl fun i _ => (hy i).symm
      _ = 0 := by rw [Finset.sum_add_distrib, mass_pair hp h ha hb, mass_origin h, add_zero]
  exact (hy j).trans ((mul_eq_zero.mp z).resolve_left
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

theorem off_origin (hp : 5 ≤ p) (h : ready A B) {j : ZMod p} (hj : j ≠ 0) :
    delta A B 0 0 j = 0 := by
  have hb : -(j^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hj)
  have z := vanish hp h one_ne_zero hb (expo 1 (-(j^2)) j)
  rw [at_single _ _ j (lone (by omega) hj)] at z
  have e := opposite hp h one_ne_zero hb j
  rwa [z, zero_add] at e

theorem origin (hp : 5 ≤ p) (h : ready A B) (j : ZMod p) : A 0 j = B 0 j := by
  apply sub_eq_zero.mp
  change delta A B 0 0 j = 0
  by_cases hj : j = 0
  · subst j
    have z := mass_origin h
    rw [Finset.sum_eq_single 0] at z
    · exact z
    · exact fun i _ hi => off_origin hp h hi
    · simp
  · exact off_origin hp h hj

theorem nonzero_rows (hp : 5 ≤ p) (h : ready A B) {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (j : ZMod p) : A a j = B b j := by
  have e := opposite hp h ha hb j
  simpa only [delta, origin hp h j, sub_self, add_zero, sub_eq_zero] using e

end BHT10.Rational
