module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Minpoly.Field

public section

/- A sufficient order-14 split guard, not a historical place, enumeration, or receipt. Use q
primitive of order 14 and ψ=−q; the root t of order seven is in a field of characteristic 1583.
The Fourier signs here are positive at split key j and negative in inversion. -/
noncomputable section
namespace RF.T41.Fourteen
open Polynomial

/-- Residue field modulo seven. -/
abbrev I := ZMod 7

theorem seven_root {q : ℂ} (hq : IsPrimitiveRoot q 14) : IsPrimitiveRoot (-q) 7 := by
  have sq : q^7 * q^7 = 1 := by rw [← pow_add]; exact hq.pow_eq_one
  have nz : q^7 - 1 ≠ 0 :=
    sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hneg : q^7 = -1 := by
    have m : (q^7 - 1) * (q^7 + 1) = 0 := by
      calc
        _ = q^7 * q^7 - 1 := by ring
        _ = _ := by rw [sq, sub_self]
    exact sub_eq_zero.mp (by rw [sub_neg_eq_add]; exact (mul_eq_zero.mp m).resolve_left nz)
  have h2 : IsPrimitiveRoot (q^2) 7 :=
    IsPrimitiveRoot.pow (a := 2) (b := 7) (n := 14) (by decide) hq rfl
  have h4 := h2.pow_of_coprime 4 (by decide)
  rw [← pow_mul, show (2 : ℕ)*4 = 7+1 by decide, pow_succ, hneg, neg_one_mul] at h4
  exact h4

variable {E : Type*} [Field E]

/-- Power of the chosen element indexed by a residue modulo seven. -/
@[expose] def wave (z : E) (i : I) : E := z^i.val

/-- Fourier sum of the coefficients on the seven residues. -/
@[expose] def spec (z : E) (c : I → ℤ) (j : I) : E :=
  ∑ i : I, (c i : E) * wave z (i*j)

private theorem wave_add (z : E) (hz : z^7 = 1) (i j : I) :
    wave z (i+j) = wave z i * wave z j := by
  unfold wave
  rw [ZMod.val_add, ← pow_add]
  calc
    _ = z^((i.val+j.val)%7 + 7*((i.val+j.val)/7)) := by
      rw [pow_add, pow_mul, hz, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem power_key (z : E) (hz : z^7 = 1) (j : I) (n : ℕ) :
    wave z ((n : I)*j) = wave z j ^ n := by
  induction n with
  | zero => simp [wave]
  | succ n h =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, wave_add z hz, h, pow_succ]

private theorem cancel (z : E) (hz : IsPrimitiveRoot z 7)
    (k : I) (hk : k ≠ 0) : (∑ t : I, wave z (k*t)) = 0 := by
  have hn : wave z k ≠ 1 := by
    intro e
    apply hk
    apply ZMod.val_injective 7
    apply hz.pow_inj (ZMod.val_lt k) (ZMod.val_lt (0 : I))
    simpa [wave] using e
  let w := ∑ t : I, wave z (k*t)
  have eq : w * wave z k = w := by
    dsimp [w]
    rw [Finset.sum_mul]
    calc
      _ = ∑ t : I, wave z (k*(t+1)) := by
        refine Finset.sum_congr rfl ?_
        intro t _
        rw [mul_add, mul_one, wave_add z hz.pow_eq_one]
      _ = _ := Equiv.sum_comp (Equiv.addRight (1 : I)) (fun t : I => wave z (k*t))
  have hh : w * (wave z k - 1) = 0 := by rw [mul_sub, eq, mul_one, sub_self]
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hn)

private theorem inverse (z : E) (hz : IsPrimitiveRoot z 7) (c : I → ℤ) (k : I) :
    (∑ j : I, spec z c j * wave z (-(k*j))) = 7 * (c k : E) := by
  simp only [spec, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : I, (c i : E) * (∑ j : I, wave z ((i-k)*j)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [mul_assoc, ← wave_add z hz.pow_eq_one, show i*j + -(k*j) = (i-k)*j by ring]
    _ = _ := by
      rw [Finset.sum_eq_single k]
      · have card : Fintype.card I = 7 := by decide
        simp [wave, card, mul_comm]
      · intro i _ hi
        rw [cancel z hz _ (sub_ne_zero.mpr hi), mul_zero]
      · simp

private theorem difference (z : E) (hz : IsPrimitiveRoot z 7) (c : I → ℤ) (i k : I) :
    7 * ((c i : E) - (c k : E)) =
      ∑ j ∈ Finset.univ.erase (0 : I), spec z c j *
        (wave z (-(i*j)) - wave z (-(k*j))) := by
  have h := Finset.sum_erase_add (Finset.univ : Finset I)
    (fun j => spec z c j * (wave z (-(i*j)) - wave z (-(k*j)))) (Finset.mem_univ 0)
  simp only [mul_zero, neg_zero, sub_self, add_zero] at h
  rw [h]
  simp only [mul_sub, Finset.sum_sub_distrib, inverse z hz]

private theorem constant_of_zero (z : E) (hz : IsPrimitiveRoot z 7) (h7 : (7 : E) ≠ 0)
    (c : I → ℤ) (hv : ∀ j : I, j ≠ 0 → spec z c j = 0) (i k : I) :
    (c i : E) = (c k : E) := by
  have d : 7 * ((c i : E) - (c k : E)) = 0 := by
    rw [difference z hz]
    refine Finset.sum_eq_zero ?_
    intro j hj
    rw [hv j (Finset.mem_erase.mp hj).1, zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left h7)

private theorem zero_of_constant (z : E) (hz : IsPrimitiveRoot z 7)
    (c : I → ℤ) (hc : ∀ i k, c i = c k) (j : I) (hj : j ≠ 0) :
    spec z c j = 0 := by
  calc
    _ = (c 0 : E) * (∑ i : I, wave z (j*i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hc i 0, mul_comm i j]
    _ = _ := by rw [cancel z hz j hj, mul_zero]

private def P (c : I → ℤ) : Polynomial ℚ :=
  ∑ i : I, (c i : Polynomial ℚ) * X^i.val

private theorem eval_at (z : ℂ) (hz : IsPrimitiveRoot z 7) (c : I → ℤ) (j : I) :
    aeval (wave z j) (P c) = spec z c j := by
  simp only [P, spec, map_sum, map_mul, map_intCast, map_pow, aeval_X]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hi : ∀ k : I, (k.val : I) = k := by decide
  rw [← power_key z hz.pow_eq_one j i.val, hi]

/-- No injectivity in the residue field is presumed. Vanishing at the
one complex root forces all six complex images to vanish over ℚ. -/
private theorem conjugates (z : ℂ) (hz : IsPrimitiveRoot z 7)
    (c : I → ℤ) (hv : spec z c 1 = 0) (j : I) (hj : j ≠ 0) :
    spec z c j = 0 := by
  have hw : wave z 1 = z := by unfold wave; rw [show (1 : I).val = 1 by decide, pow_one]
  have he : aeval z (P c) = 0 := by simpa only [hw, hv] using eval_at z hz c 1
  obtain ⟨R, hR⟩ := minpoly.dvd ℚ z he
  have cop : ∀ j : I, j ≠ 0 → j.val.Coprime 7 := by decide
  have hj' : IsPrimitiveRoot (wave z j) 7 := hz.pow_of_coprime j.val (cop j hj)
  have same : minpoly ℚ z = minpoly ℚ (wave z j) :=
    (cyclotomic_eq_minpoly_rat hz (by decide)).symm.trans
      (cyclotomic_eq_minpoly_rat hj' (by decide))
  rw [← eval_at z hz c j, hR, same, map_mul, minpoly.aeval, zero_mul]

/- The seventh root of unity below is complex. The F7 moments apply only to integer coefficients
and exponent labels, not a nontrivial root in F7. -/

theorem spec_one_iff_constant (ψ : ℂ) (hp : IsPrimitiveRoot ψ 7) (c : I → ℤ) :
    spec ψ c 1 = 0 ↔ ∀ i k, c i = c k := by
  constructor
  · intro hv i k
    have e := constant_of_zero ψ hp (by norm_num) c (conjugates ψ hp c hv) i k
    exact_mod_cast e
  · intro hc
    exact zero_of_constant ψ hp c hc 1 (by decide)

theorem spec_one_augmentation (ψ : ℂ) (hp : IsPrimitiveRoot ψ 7)
    (c : I → ℤ) (hv : spec ψ c 1 = 0) :
    (∑ i : I, c i) = 7 * c 0 := by
  calc
    _ = ∑ _i : I, c 0 :=
      Finset.sum_congr rfl (fun i _ => (spec_one_iff_constant ψ hp c).mp hv i 0)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card I = 7 by decide,
        nsmul_eq_mul]; norm_num

theorem spec_one_aug_zero (ψ : ℂ) (hp : IsPrimitiveRoot ψ 7)
    (c : I → ℤ) (hv : spec ψ c 1 = 0) (hs : (∑ i : I, c i) = 0) :
    ∀ i, c i = 0 := by
  have a := spec_one_augmentation ψ hp c hv
  rw [hs] at a
  intro i
  rw [(spec_one_iff_constant ψ hp c).mp hv i 0]
  omega

/-- Global parity of the coefficients of a Laurent sum that is
twice a second integral Laurent sum at the SAME complex root.
This does not reduce at one chosen prime over 2. -/
theorem spec_one_even (ψ : ℂ) (hp : IsPrimitiveRoot ψ 7)
    (c d : I → ℤ) (h : spec ψ c 1 = 2 * spec ψ d 1) (i k : I) :
    (2 : ℤ) ∣ c i - c k := by
  have he : spec ψ (fun j => c j - 2 * d j) 1 = 0 := by
    calc
      _ = spec ψ c 1 - 2 * spec ψ d 1 := by
        unfold spec
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        ring
      _ = _ := sub_eq_zero.mpr h
  have hc := (spec_one_iff_constant ψ hp _).mp he i k
  change c i - 2 * d i = c k - 2 * d k at hc
  exact ⟨d i - d k, by omega⟩

/-- Sum of seventh-root powers over the selected subset after dilation. -/
@[expose] def periodSeven (ψ : ℂ) (N : Finset I) (a : I) : ℂ :=
  ∑ i ∈ N, wave ψ (a*i)

end RF.T41.Fourteen
