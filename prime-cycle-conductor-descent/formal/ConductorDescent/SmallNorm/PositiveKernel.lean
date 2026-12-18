module

public import ConductorDescent.Boundary.Roots

/-!
# A positive weight on the primitive powers of a 105th root

Take the three differences with steps 15, 21 and 35 of an integer
sequence. Its Fourier transform is zero at every nonunit. The squared
moduli of the transform therefore give nonnegative weights supported
on the units. Orthogonality evaluates each weighted sum exactly by an
integer autocorrelation.

Start with the nearest integers to 100 cos(2πi/105). For each step
s, replace the sequence a by a(i) − a(i − s), with indices modulo
105. Only the residue sums and autocorrelation are used below.
-/

public section

namespace ConductorDescent.SmallNorm.Positive

open Boundary Finset

private def coefficients : ℕ :=
    0x812e8f44204f27436998c85e2c958a8522813ca0512814ca8572e17cc86a +
    0x593c661eff78b8da6c156a5d0e73309346621067d3c1ceda6831d7ab5552 * 2 ^ 240 +
    0xad592db74be60f1791cb67343a4d4eb35bb0d7ec363b0d76b355a7d16733 * 2 ^ 480 +
    0x6f3a9f5088c49a714caf5cb0d98d5703a9ef0084c5a412b9a4f68f51 * 2 ^ 720

private def coefficient (i : Fin 105) : ℤ :=
  (((coefficients >>> (9 * i.val)) % 512 : ℕ) : ℤ) - 256

/-- The integer autocorrelation packed into 22-bit fields. -/
@[expose]
def correlations : ℕ :=
    0x4ab1ad5e5b36340ddb68fb76b9adf9db784d48e274138d60be3e1d390430 +
    0xeeb5e923b0aa0feabda8eb49a02e663bbe62870bd0bc747f72d699cf283f * 2 ^ 240 +
    0x8fb763f0b9a6f036f9ba5d62b17b82f605fb6877a8a35ba093563664b299 * 2 ^ 480 +
    0xacd8bc31132b5f4da9903ada28fd34543fb212382e4df7a14cf5e58acb57 * 2 ^ 720 +
    0x5cb1bfbc86fef21c572c743af1e20787e2da214f688da5125d910a26de2b * 2 ^ 960 +
    0x640cad7d2f0c44aeb36289b7897644236944853da1f8b687881e1d0ebc71 * 2 ^ 1200 +
    0xe969bc0d8fc2e5e3edd62b2d533d7937de848e0b90fec83f4d14eb68a36a * 2 ^ 1440 +
    0x3aa83faa48ec27bad7992ca64d58d8d6e821dea2817ed9ee0bd758ac5be6 * 2 ^ 1680 +
    0xed8d0375796cd2ac6b3ca0fcb5a671d1fdc2f42ef98a1b998eed2680af6a * 2 ^ 1920 +
    0x38f874e3582f89d04e135237e76dddae6b6da3 * 2 ^ 2160

/-- A single coefficient of the positive test. -/
@[expose]
def kernel (i : Fin 105) : ℤ :=
  (((correlations >>> (22 * i.val)) % 4194304 : ℕ) : ℤ) - 2097152

private theorem correlation : ∀ d : Fin 105,
    kernel d = ∑ i, coefficient i * coefficient (i + d) := by
  decide +kernel

private def Cancels (m : ℕ) : Prop :=
  ∀ j : Fin m, (∑ i : Fin 105, if i.val % m = j.val then coefficient i else 0) = 0

private theorem vanishings : Cancels 15 ∧ Cancels 21 ∧ Cancels 35 := by
  unfold Cancels
  decide +kernel

variable {ξ : ℂ}

/-- Character evaluation at frequency u. -/
@[expose]
noncomputable def character (ξ : ℂ) (u i : Fin 105) : ℂ := (ξ ^ u.val) ^ i.val

theorem character_add (h : IsPrimitiveRoot ξ 105) (u i j : Fin 105) :
    character ξ u (i + j) = character ξ u i * character ξ u j := by
  rw [character, character, character, ← pow_add, Fin.val_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (by rw [pow_right_comm, h.pow_eq_one, one_pow])

theorem character_sub (h : IsPrimitiveRoot ξ 105) (u i j : Fin 105) :
    character ξ u (i - j) = character ξ u i * star (character ξ u j) := by
  have letter : IsLetter 105 (character ξ u j) := by
    change ((ξ ^ u.val) ^ j.val) ^ 105 = 1
    rw [pow_right_comm, pow_right_comm ξ, h.pow_eq_one, one_pow, one_pow]
  rw [star_eq_inv (by decide : 105 ≠ 0) letter, ← div_eq_mul_inv,
    eq_div_iff (letter_ne_zero (by decide) letter), ← character_add h, sub_add_cancel]

private theorem orthogonal (h : IsPrimitiveRoot ξ 105) (d : Fin 105) :
    ∑ u, character ξ u d = if d = 0 then 105 else 0 := by
  by_cases zero : d = 0
  · simp [zero, character]
  rw [ite_eq_right zero]
  have ne : ξ ^ d.val ≠ 1 := fun eq =>
    zero (Fin.ext (Nat.eq_zero_of_dvd_of_lt ((h.pow_eq_one_iff_dvd _).mp eq) d.isLt))
  apply (mul_eq_mul_left_iff.mp (show (∑ u, character ξ u d) * ξ ^ d.val =
      (∑ u, character ξ u d) * 1 from ?_)).resolve_left ne
  rw [sum_mul, mul_one]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Fin 105)) fun u => character ξ u d)
  refine sum_congr rfl fun u _ => ?_
  change character ξ u d * ξ ^ d.val = character ξ (u + 1) d
  have sym (i j : Fin 105) : character ξ i j = character ξ j i := pow_right_comm ξ _ _
  rw [sym, sym (u + 1), character_add h]
  simp only [character, Fin.val_one, pow_one]

private noncomputable def transform (ξ : ℂ) (u : Fin 105) : ℂ :=
  ∑ i, (coefficient i : ℂ) * character ξ u i

private theorem vanishes {u : Fin 105} {m : ℕ} (hm : 0 < m) (cancel : Cancels m)
    (eq : (ξ ^ u.val) ^ m = 1) : transform ξ u = 0 := by
  let f (i : Fin 105) : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
  rw [transform, ← sum_fiberwise _ f]
  refine sum_eq_zero fun j _ => ?_
  have k : ∑ i ∈ univ.filter (fun i => f i = j), (coefficient i : ℂ) = 0 := by
    rw [sum_filter]
    simp only [Fin.ext_iff, f]
    exact_mod_cast cancel j
  rw [← zero_mul ((ξ ^ u.val) ^ j.val), ← k, sum_mul]
  apply sum_congr rfl
  intro i hi
  have e : i.val % m = j.val := congrArg Fin.val (mem_filter.mp hi).2
  rw [character, ← e, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) eq]

private theorem supported (h : IsPrimitiveRoot ξ 105) {u : Fin 105}
    (bad : ¬ u.val.Coprime 105) : transform ξ u = 0 := by
  have split : ∀ i : Fin 105, ¬ i.val.Coprime 105 →
      105 ∣ i.val * 15 ∨ 105 ∣ i.val * 21 ∨ 105 ∣ i.val * 35 := by decide +kernel
  rcases split u bad with dv | dv | dv
  · exact vanishes (by decide) vanishings.1 (by rw [← pow_mul, h.pow_eq_one_iff_dvd]; exact dv)
  · exact vanishes (by decide) vanishings.2.1 (by rw [← pow_mul, h.pow_eq_one_iff_dvd]; exact dv)
  exact vanishes (by decide) vanishings.2.2 (by rw [← pow_mul, h.pow_eq_one_iff_dvd]; exact dv)

private theorem average (h : IsPrimitiveRoot ξ 105) (d : Fin 105) :
    (∑ u, ((‖transform ξ u‖ ^ 2 : ℝ) : ℂ) * character ξ u d) = 105 * (kernel d : ℂ) := by
  let a (i : Fin 105) := (coefficient i : ℂ)
  have expand (u : Fin 105) :
      ((‖transform ξ u‖ ^ 2 : ℝ) : ℂ) * character ξ u d =
        ∑ i, ∑ j, (a i * a j) * character ξ u (i + d - j) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, transform, star_sum,
      sum_mul_sum]
    simp only [sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [character_sub h, character_add h, star_mul', star_intCast]
    unfold a
    ring
  simp_rw [expand]
  rw [sum_comm, correlation, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, orthogonal h, sub_eq_zero, mul_ite, mul_zero]
  rw [sum_ite_eq_of_mem _ (i + d) _ (mem_univ _)]
  rw [Int.cast_mul, mul_comm 105]

/-- The sum of pair weights, including the diagonal, in an ordered expansion. -/
@[expose]
def energy (X : Fin 5 → Fin 105) : ℤ :=
  ∑ i, ∑ j, kernel (X i - X j)

/-- Evaluate one pentad at a frequency. -/
@[expose]
noncomputable def value (ξ : ℂ) (u : Fin 105) (X : Fin 5 → Fin 105) : ℂ :=
  ∑ i, character ξ u (X i)

private theorem average_energy (h : IsPrimitiveRoot ξ 105) (X : Fin 5 → Fin 105) :
    (∑ u, ‖transform ξ u‖ ^ 2 * ‖value ξ u X‖ ^ 2) = 105 * (energy X : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, energy]
  simp only [Complex.ofReal_ofNat, Complex.ofReal_mul, Int.cast_sum, mul_sum]
  have expand (u : Fin 105) : ((‖value ξ u X‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, character ξ u (X i - X j) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, value, star_sum, sum_mul_sum]
    simp only [character_sub h]
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => average h _

theorem integral_bound (h : IsPrimitiveRoot ξ 105) (X Y : Fin 5 → Fin 105) (m : ℕ)
    (bound : ∀ u : Fin 105, u.val.Coprime 105 →
      ‖value ξ u X‖ ^ 2 + ‖value ξ u Y‖ ^ 2 ≤ m) :
    energy X + energy Y ≤ m * kernel 0 := by
  have norm : (∑ u, ‖transform ξ u‖ ^ 2) = 105 * (kernel 0 : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
    simpa only [character, Fin.val_zero, pow_zero, mul_one] using average h 0
  have step (u : Fin 105) : ‖transform ξ u‖ ^ 2 * (‖value ξ u X‖ ^ 2 + ‖value ξ u Y‖ ^ 2)
      ≤ ‖transform ξ u‖ ^ 2 * m := by
    by_cases good : u.val.Coprime 105
    · exact mul_le_mul_of_nonneg_left (bound u good) (sq_nonneg _)
    simp [supported h good]
  have test := sum_le_sum (s := univ) (fun u _ => step u)
  simp only [mul_add, sum_add_distrib, average_energy h] at test
  rw [← sum_mul, norm] at test
  have real : (energy X : ℝ) + energy Y ≤ m * (kernel 0 : ℝ) := by linarith only [test]
  exact_mod_cast real

end ConductorDescent.SmallNorm.Positive
