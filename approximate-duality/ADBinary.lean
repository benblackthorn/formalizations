module

public import ApproximateDuality
import ADCosets

/-! # Theorem 1.1 from Theorem 1.2

Main §1: taking `q = 2` and unit weights in `duality` proves `binary`, by identifying a
binary vector `y` with the character `x ↦ (-1)^(x·y)` on `Fin n → ZMod 2`. -/

public section
noncomputable section

namespace ApproximateDuality

/-! ## The binary sign -/

/-- Every binary residue is `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The sign `(-1)^a` of a binary residue, as a complex number. -/
def binarySign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

/-- The binary sign is a real sign. -/
theorem binarySign_eq_ofReal (a : ZMod 2) :
    binarySign a = ((if a = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) := by
  unfold binarySign
  split_ifs <;> simp

/-- The binary sign has modulus one. -/
theorem norm_binarySign (a : ZMod 2) : ‖binarySign a‖ = 1 := by
  unfold binarySign
  split_ifs <;> simp

/-- The binary sign is a character: `(-1)^(a+b) = (-1)^a (-1)^b`. -/
theorem binarySign_add (a b : ZMod 2) : binarySign (a + b) = binarySign a * binarySign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [binarySign, h11, h1]

/-- The binary sign equals one exactly at zero. -/
theorem binarySign_eq_one_iff (a : ZMod 2) : binarySign a = 1 ↔ a = 0 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl
  · simp [binarySign]
  · norm_num [binarySign, h1]

/-- The binary sign determines the residue. -/
theorem binarySign_injective : Function.Injective binarySign := by
  intro a b hab
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · rfl
  · norm_num [binarySign, h1] at hab
  · norm_num [binarySign, h1] at hab
  · rfl

/-! ## The dot product -/

/-- The dot product is additive in the first vector. -/
theorem dot_add_left {n m : ℕ} (x x' y : Fin n → ZMod m) :
    dot (x + x') y = dot x y + dot x' y := by
  simp [dot, add_mul, Finset.sum_add_distrib]

/-- The dot product is additive in the second vector. -/
theorem dot_add_right {n m : ℕ} (x y y' : Fin n → ZMod m) :
    dot x (y + y') = dot x y + dot x y' := by
  simp [dot, mul_add, Finset.sum_add_distrib]

/-- Pairing with a unit vector on the right reads off a coordinate. -/
theorem dot_single_right {n m : ℕ} (x : Fin n → ZMod m) (i : Fin n) :
    dot x (Pi.single i 1) = x i := by
  simp [dot, Pi.single_apply]

/-- Pairing with a unit vector on the left reads off a coordinate. -/
theorem dot_single_left {n m : ℕ} (y : Fin n → ZMod m) (i : Fin n) :
    dot (Pi.single i 1) y = y i := by
  simp [dot, Pi.single_apply]

/-! ## The sign pairing -/

/-- The sign pairing `(x, y) ↦ (-1)^(x·y)` on binary vectors. -/
@[expose] def signPairing (n : ℕ) (x y : Fin n → ZMod 2) : ℂ := binarySign (dot x y)

/-- The sign pairing is a perfect bicharacter on `Fin n → ZMod 2`. -/
theorem perfect_signPairing (n : ℕ) : perfect (signPairing n) := by
  refine ⟨fun x y => norm_binarySign _, fun x x' y => ?_, fun x y y' => ?_,
    fun x hx => ?_, fun y hy => ?_⟩
  · simp only [signPairing, dot_add_left, binarySign_add]
  · simp only [signPairing, dot_add_right, binarySign_add]
  · funext i
    have hi := hx (Pi.single i 1)
    rw [signPairing, dot_single_right, binarySign_eq_one_iff] at hi
    simpa using hi
  · funext i
    have hi := hy (Pi.single i 1)
    rw [signPairing, dot_single_left, binarySign_eq_one_iff] at hi
    simpa using hi

/-- Binary vectors are killed by two. -/
theorem two_nsmul_binary {n : ℕ} (x : Fin n → ZMod 2) : 2 • x = 0 := by
  funext i
  have key : ∀ a : ZMod 2, 2 • a = 0 := by decide
  simpa using key (x i)

/-- The binary cube `Fin n → ZMod 2` has log size `n` bits. -/
theorem bits_card_binary (n : ℕ) : bits (Fintype.card (Fin n → ZMod 2)) = n := by
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [hcard, bits]
  push_cast
  rw [Real.log_pow, mul_div_assoc, div_self hlog, mul_one]

/-- With unit weights, the complex sign bias has the modulus of the real binary bias. -/
theorem norm_signBias {n : ℕ} (p r : Law (Fin n → ZMod 2)) :
    ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * 1 * 1 * signPairing n x y‖ =
      |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  simp only [signPairing, binarySign_eq_ofReal, mul_one]
  push_cast
  rfl

/-- A rectangle is constant for the sign pairing exactly when it is constant for the
dot product. -/
theorem rectangle_signPairing_iff {n : ℕ} (p r : Law (Fin n → ZMod 2)) (L : ℝ) :
    rectangle p r (signPairing n) L ↔ rectangle p r dot L := by
  constructor
  · rintro ⟨H, K, x, y, hp, hr, hc⟩
    exact ⟨H, K, x, y, hp, hr, fun z w hz hw => binarySign_injective (hc z w hz hw)⟩
  · rintro ⟨H, K, x, y, hp, hr, hc⟩
    exact ⟨H, K, x, y, hp, hr, fun z w hz hw => congrArg binarySign (hc z w hz hw)⟩

/-! ## Theorem 1.1 -/

/-! ## Most likely points -/

section Points

variable {G D A : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

/-- A larger loss gives a weaker rectangle condition. -/
theorem rectangle_mono {p : Law G} {r : Law D} {e : G → D → A} {L L' : ℝ} (hL : L ≤ L')
    (hR : rectangle p r e L) : rectangle p r e L' := by
  obtain ⟨H, K, x, y, hp, hr, hc⟩ := hR
  have h2 : (2 : ℝ) ^ (-L') ≤ (2 : ℝ) ^ (-L) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact ⟨H, K, x, y, h2.trans hp, h2.trans hr, hc⟩

/-- The coset of the trivial subgroup through `x` carries the mass of `x`. -/
theorem cosetMass_bot (p : Law G) (x : G) : cosetMass p ⊥ x = p.mass x := by
  classical
  unfold cosetMass
  simp [AddSubgroup.mem_bot, sub_eq_zero]

/-- Some point carries at least the average mass `1 / |G|`. -/
theorem exists_inv_card_le_mass (p : Law G) : ∃ x, (Fintype.card G : ℝ)⁻¹ ≤ p.mass x := by
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨0, Finset.mem_univ _⟩
    (f := fun _ => (Fintype.card G : ℝ)⁻¹) (g := p.mass) (by
      rw [p.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
  exact ⟨x, hx⟩

/-- A most likely point on each side is a constant rectangle with loss `L`
whenever `2^(-L)` is at most `1/|G|` and `1/|D|`. -/
theorem rectangle_of_points (p : Law G) (r : Law D) (e : G → D → A) {L : ℝ}
    (hG : (2 : ℝ) ^ (-L) ≤ (Fintype.card G : ℝ)⁻¹)
    (hD : (2 : ℝ) ^ (-L) ≤ (Fintype.card D : ℝ)⁻¹) : rectangle p r e L := by
  obtain ⟨x, hx⟩ := exists_inv_card_le_mass p
  obtain ⟨y, hy⟩ := exists_inv_card_le_mass r
  refine ⟨⊥, ⊥, x, y, ?_, ?_, ?_⟩
  · rw [cosetMass_bot]
    exact hG.trans hx
  · rw [cosetMass_bot]
    exact hD.trans hy
  · intro z w hz hw
    rw [AddSubgroup.mem_bot, sub_eq_zero] at hz hw
    rw [hz, hw]

end Points

/-- In the binary cube a most likely point on each side costs at most `n` bits. -/
theorem rectangle_binary_points {n : ℕ} {A : Type} (p r : Law (Fin n → ZMod 2))
    (e : (Fin n → ZMod 2) → (Fin n → ZMod 2) → A) : rectangle p r e n := by
  have h : (2 : ℝ) ^ (-(n : ℝ)) = (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    simp
  exact rectangle_of_points p r e h.le h.le

/-- At perfect bias the full supports suffice: the cosets spanned by the two supports carry
all of the mass and a constant dot product, so nothing is lost. -/
theorem rectangle_binary_perfect_bias {n : ℕ} (p r : Law (Fin n → ZMod 2))
    (hbias : 1 ≤ |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)|) :
    rectangle p r dot 0 := by
  apply (rectangle_signPairing_iff p r 0).mp
  apply full_bias_rectangle p r _ (perfect_signPairing n)
  rw [← norm_signBias] at hbias
  simpa only [mul_one] using hbias

/-- The point bounds hold without any outside input. At `h = 0` the full supports lose nothing,
and for `h ≥ n` a most likely point on each side loses at most `n ≤ √(nh)` bits. -/
theorem binary_points {n : ℕ} (p r : Law (Fin n → ZMod 2)) (h : ℝ) (hh : h = 0 ∨ (n : ℝ) ≤ h)
    (hbias : (2 : ℝ) ^ (-h) ≤
      |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)|) :
    rectangle p r dot (Real.sqrt (n * h)) := by
  rcases hh with rfl | hnh
  · rw [mul_zero, Real.sqrt_zero]
    rw [neg_zero, Real.rpow_zero] at hbias
    exact rectangle_binary_perfect_bias p r hbias
  · refine rectangle_mono ?_ (rectangle_binary_points p r dot)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.le_sqrt hn0 (by nlinarith)]
    nlinarith

/-! ## Uniform sets -/

section Uniform

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The uniform law on a nonempty finite set. -/
def uniformLaw (S : Finset G) (hS : S.Nonempty) : Law G where
  mass x := if x ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg x := by
    split_ifs <;> positivity
  total := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hS.card_pos.ne')

/-- The mass of the uniform law. -/
theorem uniformLaw_mass (S : Finset G) (hS : S.Nonempty) (x : G) :
    (uniformLaw S hS).mass x = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  simp only [uniformLaw]

open Classical in
/-- Under the uniform law a coset has the relative size of its intersection with the set. -/
theorem cosetMass_uniformLaw [AddCommGroup G] (S : Finset G) (hS : S.Nonempty)
    (H : AddSubgroup G) (x : G) :
    cosetMass (uniformLaw S hS) H x = ((S.filter (fun z => z - x ∈ H)).card : ℝ) / S.card := by
  unfold cosetMass
  simp only [uniformLaw_mass]
  have hswap : ∀ z, (if z - x ∈ H then (if z ∈ S then (S.card : ℝ)⁻¹ else 0) else 0) =
      if z ∈ S then (if z - x ∈ H then (S.card : ℝ)⁻¹ else 0) else 0 := by
    intro z
    split_ifs <;> rfl
  simp only [hswap]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

end Uniform

end ApproximateDuality
