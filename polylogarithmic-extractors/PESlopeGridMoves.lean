module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
noncomputable section

/-! # Cube permutations and their action on orders and frequencies -/

section

namespace PolylogExtractors.Grid

/-- Unit translations are numbered from zero. -/
@[expose] def unitStep (a : ℕ) (j : Fin 3) : ZMod a × ZMod a × ZMod a :=
  if j.val = 0 then (1, 0, 0) else if j.val = 1 then (0, 1, 0) else (0, 0, 1)

/-- Permute the modular cube by adding one in coordinate `j`. -/
@[expose] def cubeShift (a : ℕ) (j : Fin 3) : Equiv.Perm (ZMod a × ZMod a × ZMod a) :=
  Equiv.addRight (unitStep a j)

theorem cubeShift_apply (a : ℕ) (j : Fin 3) (x : ZMod a × ZMod a × ZMod a) :
    cubeShift a j x = x + unitStep a j := rfl

/-- A translation fixes the frequency and contributes only a phase. -/
@[expose] def dualShift (a : ℕ) : Equiv.Perm (ZMod a × ZMod a × ZMod a) :=
  Equiv.refl _

theorem cubeShift_dot (a : ℕ) (j : Fin 3) (x v : ZMod a × ZMod a × ZMod a) :
    (cubeShift a j x).1 * v.1 + (cubeShift a j x).2.1 * v.2.1 +
      (cubeShift a j x).2.2 * v.2.2 =
    (unitStep a j).1 * v.1 + (unitStep a j).2.1 * v.2.1 + (unitStep a j).2.2 * v.2.2 +
      (x.1 * (dualShift a v).1 + x.2.1 * (dualShift a v).2.1 +
        x.2.2 * (dualShift a v).2.2) := by
  simp only [cubeShift_apply, Prod.fst_add, Prod.snd_add, dualShift, Equiv.refl_apply]
  ring

/-- Choose coefficient three or minus three for the horizontal shear. -/
@[expose] def shearH (pos : Bool) : ℤ := if pos then 3 else -3

/-- The action on points fixes coordinate i and changes coordinates j and 3. -/
@[expose] def cubeShear (a : ℕ) (axis pos : Bool) (b : ℤ) :
    Equiv.Perm (ZMod a × ZMod a × ZMod a) where
  toFun x := if axis then (x.1, x.2.1 + shearH pos * x.1, x.2.2 + b * x.1)
    else (x.1 + shearH pos * x.2.1, x.2.1, x.2.2 + b * x.2.1)
  invFun x := if axis then (x.1, x.2.1 - shearH pos * x.1, x.2.2 - b * x.1)
    else (x.1 - shearH pos * x.2.1, x.2.1, x.2.2 - b * x.2.1)
  left_inv x := by cases axis <;> simp
  right_inv x := by cases axis <;> simp

/-- The transpose action on frequencies changes only coordinate i. -/
@[expose] def dualShear (a : ℕ) (axis pos : Bool) (b : ℤ) :
    Equiv.Perm (ZMod a × ZMod a × ZMod a) where
  toFun v := if axis then (v.1 + shearH pos * v.2.1 + b * v.2.2, v.2.1, v.2.2)
    else (v.1, v.2.1 + shearH pos * v.1 + b * v.2.2, v.2.2)
  invFun v := if axis then (v.1 - b * v.2.2 - shearH pos * v.2.1, v.2.1, v.2.2)
    else (v.1, v.2.1 - b * v.2.2 - shearH pos * v.1, v.2.2)
  left_inv v := by cases axis <;> simp
  right_inv v := by cases axis <;> simp

theorem dualShear_zero (a : ℕ) (axis pos : Bool) (b : ℤ) :
    dualShear a axis pos b 0 = 0 := by
  cases axis <;> simp [dualShear]

theorem cubeShear_dot (a : ℕ) (axis pos : Bool) (b : ℤ)
    (x v : ZMod a × ZMod a × ZMod a) :
    (cubeShear a axis pos b x).1 * v.1 + (cubeShear a axis pos b x).2.1 * v.2.1 +
      (cubeShear a axis pos b x).2.2 * v.2.2 =
    x.1 * (dualShear a axis pos b v).1 + x.2.1 * (dualShear a axis pos b v).2.1 +
      x.2.2 * (dualShear a axis pos b v).2.2 := by
  cases axis <;> simp [cubeShear, dualShear] <;> ring

/-- Apply the plane shear to the order parameter modulo `Q`. -/
@[expose] def planeShear (Q : ℕ) (axis pos : Bool) : Equiv.Perm (ZMod Q × ZMod Q) where
  toFun t := if axis then (t.1 + shearH pos * t.2, t.2)
    else (t.1, t.2 + shearH pos * t.1)
  invFun t := if axis then (t.1 - shearH pos * t.2, t.2)
    else (t.1, t.2 - shearH pos * t.1)
  left_inv t := by cases axis <;> simp
  right_inv t := by cases axis <;> simp

variable {Q : ℕ}

/-- The negative Euclidean quotient selects the integer shift in the list of maps. -/
@[expose] def shearB (axis pos : Bool) (t : ZMod Q × ZMod Q) : ℤ :=
  if axis then -(((t.1.val : ℤ) + shearH pos * t.2.val) / Q)
  else -(((t.2.val : ℤ) + shearH pos * t.1.val) / Q)

private theorem shear_val (hQ : 0 < Q) (pos : Bool) (x y : ZMod Q) :
    ((x + shearH pos * y).val : ℤ) = (x.val : ℤ) + shearH pos * y.val +
      (-(((x.val : ℤ) + shearH pos * y.val) / Q)) * Q := by
  let _ : NeZero Q := ⟨hQ.ne'⟩
  let z := (x.val : ℤ) + shearH pos * y.val
  have hz : (z : ZMod Q) = x + shearH pos * y := by
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  change ((x + shearH pos * y).val : ℤ) = z + -(z / Q) * Q
  rw [← hz, ZMod.val_intCast, neg_mul]
  have := Int.emod_add_ediv_mul z Q
  omega

theorem planeShear_val_true (hQ : 0 < Q) (pos : Bool) (t : ZMod Q × ZMod Q) :
    ((planeShear Q true pos t).1.val : ℤ) = (t.1.val : ℤ) + shearH pos * t.2.val +
      shearB true pos t * Q :=
  shear_val hQ pos t.1 t.2

theorem planeShear_val_false (hQ : 0 < Q) (pos : Bool) (t : ZMod Q × ZMod Q) :
    ((planeShear Q false pos t).2.val : ℤ) = (t.2.val : ℤ) + shearH pos * t.1.val +
      shearB false pos t * Q :=
  shear_val hQ pos t.2 t.1

private theorem shear_quot_bound (hQ : 0 < Q) (pos : Bool) (x y : ZMod Q) :
    |-(((x.val : ℤ) + shearH pos * y.val) / Q)| ≤ 3 := by
  let _ : NeZero Q := ⟨hQ.ne'⟩
  have hx := x.val_lt
  have hy := y.val_lt
  have hp : (0 : ℤ) < Q := by omega
  let z := (x.val : ℤ) + shearH pos * y.val
  have hlo : -3 ≤ z / Q := by
    rw [Int.le_ediv_iff_mul_le hp]
    cases pos <;> dsimp [z, shearH] <;> omega
  have hhi : z / Q < 4 := by
    rw [Int.ediv_lt_iff_lt_mul hp]
    cases pos <;> dsimp [z, shearH] <;> omega
  change |-(z / Q)| ≤ 3
  rw [abs_le]
  omega

theorem abs_shearB_le (hQ : 0 < Q) (axis pos : Bool) (t : ZMod Q × ZMod Q) :
    |shearB axis pos t| ≤ 3 := by
  cases axis
  · exact shear_quot_bound hQ pos t.2 t.1
  · exact shear_quot_bound hQ pos t.1 t.2

/-- The dual permutation can vary with the original order parameter. -/
@[expose] def shearTau (a Q : ℕ) (axis pos : Bool) :
    Equiv.Perm ((ZMod Q × ZMod Q) × (ZMod a × ZMod a × ZMod a)) :=
  Equiv.prodShear (planeShear Q axis pos) fun t => dualShear a axis pos (shearB axis pos t)

end PolylogExtractors.Grid

end

/-! ## Counting tied orders on the cube -/

section

open Classical Finset

namespace PolylogExtractors.Grid

variable {a Q : ℕ}

/-- Integer score with the third coordinate weighted by the parameter modulus. -/
@[expose] def gridScore (t : ZMod Q × ZMod Q) (x : ZMod a × ZMod a × ZMod a) : ℤ :=
  (t.1.val : ℤ) * x.1.val + (t.2.val : ℤ) * x.2.1.val + (Q : ℤ) * x.2.2.val

private theorem tie_mod [NeZero a] [NeZero Q] {t : ZMod Q × ZMod Q}
    {x y : ZMod a × ZMod a × ZMod a} (h : gridScore t x = gridScore t y) :
    t.1 * (ZMod.cast x.1 - ZMod.cast y.1) +
      t.2 * (ZMod.cast x.2.1 - ZMod.cast y.2.1) = 0 := by
  have he := congrArg (fun z : ℤ => (z : ZMod Q)) h
  simp only [gridScore, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero] at he
  simp only [ZMod.natCast_val, ZMod.cast_id] at he
  rw [mul_sub, mul_sub, sub_add_sub_comm, sub_eq_zero]
  exact he

private theorem tie_equal [NeZero a] [NeZero Q] (ha : a ≤ Q)
    {t : ZMod Q × ZMod Q} {x y : ZMod a × ZMod a × ZMod a}
    (h : gridScore t x = gridScore t y)
    (hx : (ZMod.cast x.1 : ZMod Q) - ZMod.cast y.1 = 0)
    (hy : (ZMod.cast x.2.1 : ZMod Q) - ZMod.cast y.2.1 = 0) : x = y := by
  have h₁ := ZMod.cast_injective_of_le ha (sub_eq_zero.mp hx)
  have h₂ := ZMod.cast_injective_of_le ha (sub_eq_zero.mp hy)
  simp only [gridScore, h₁, h₂] at h
  have hQ : (Q : ℤ) ≠ 0 := by
    have := NeZero.ne Q
    omega
  have h₃ : (x.2.2.val : ℤ) = y.2.2.val := mul_left_cancel₀ hQ (add_left_cancel h)
  exact Prod.ext h₁ (Prod.ext h₂ (ZMod.val_injective a (by omega)))

variable [Fact Q.Prime] [NeZero a]

/-- For a distinct tied pair, one parameter coordinate determines the other. -/
theorem pair_tie_bound (ha : a ≤ Q) (x y : ZMod a × ZMod a × ZMod a) :
    (univ.filter fun t : ZMod Q × ZMod Q => x ≠ y ∧ gridScore t x = gridScore t y).card ≤ Q := by
  let D := univ.filter fun t : ZMod Q × ZMod Q => x ≠ y ∧ gridScore t x = gridScore t y
  let c := (ZMod.cast x.1 : ZMod Q) - ZMod.cast y.1
  let d := (ZMod.cast x.2.1 : ZMod Q) - ZMod.cast y.2.1
  have line (t : ZMod Q × ZMod Q) (ht : t ∈ D) : t.1 * c + t.2 * d = 0 :=
    tie_mod (mem_filter.mp ht).2.2
  suffices ∃ f : ZMod Q × ZMod Q → ZMod Q, Set.InjOn f (D : Set (ZMod Q × ZMod Q)) by
    obtain ⟨f, hf⟩ := this
    exact (card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) hf).trans_eq
      (by rw [card_univ, ZMod.card])
  by_cases hc : c = 0
  · refine ⟨Prod.fst, ?_⟩
    intro t ht u hu he
    have hd : d ≠ 0 := by
      obtain ⟨hne, htie⟩ := (mem_filter.mp ht).2
      exact fun hz => hne (tie_equal ha htie hc hz)
    have eq := (line t ht).trans (line u hu).symm
    rw [he] at eq
    exact Prod.ext he (mul_right_cancel₀ hd (add_left_cancel eq))
  · refine ⟨Prod.snd, ?_⟩
    intro t ht u hu he
    have eq := (line t ht).trans (line u hu).symm
    rw [he] at eq
    exact Prod.ext (mul_right_cancel₀ hc (add_right_cancel eq)) he

/-- Counting ordered pairs gives at most one exceptional parameter in ten thousand. -/
theorem tie_bound (hQ : 10000 * a ^ 6 < Q) :
    (univ.filter fun t : ZMod Q × ZMod Q =>
      ¬ Function.Injective (gridScore (a := a) t)).card * 10000 ≤ Q ^ 2 := by
  have ha : a ≤ Q := by
    have := Nat.le_self_pow (by decide : 6 ≠ 0) a
    omega
  let X := ZMod a × ZMod a × ZMod a
  let D (p : X × X) := univ.filter fun t : ZMod Q × ZMod Q =>
    p.1 ≠ p.2 ∧ gridScore t p.1 = gridScore t p.2
  have cover : (univ.filter fun t : ZMod Q × ZMod Q =>
      ¬ Function.Injective (gridScore (a := a) t)) ⊆ univ.biUnion D := by
    intro t ht
    by_contra h
    apply (mem_filter.mp ht).2
    intro x y he
    by_contra hxy
    exact h (mem_biUnion.mpr ⟨(x, y), mem_univ _, mem_filter.mpr ⟨mem_univ _, hxy, he⟩⟩)
  have count := (card_le_card cover).trans
    (card_biUnion_le_card_mul univ D Q (fun p _ => pair_tie_bound ha p.1 p.2))
  have pairs : (univ : Finset (X × X)).card = a ^ 6 := by
    simp only [X, card_univ, Fintype.card_prod, ZMod.card]
    ring
  rw [pairs] at count
  calc
    _ ≤ a ^ 6 * Q * 10000 := Nat.mul_le_mul_right _ count
    _ = (10000 * a ^ 6) * Q := by ring
    _ ≤ Q * Q := Nat.mul_le_mul_right _ hQ.le
    _ = Q ^ 2 := (sq Q).symm

end PolylogExtractors.Grid

end

/-! ## Fourier coefficients on a finite cube -/

section

namespace PolylogExtractors.Grid

/-- The coordinate grid and its frequency grid. -/
abbrev Cube (a : ℕ) := ZMod a × ZMod a × ZMod a

variable {a : ℕ}

/-- Pair positions with frequencies modulo the side length. -/
@[expose] def dot (x v : Cube a) : ZMod a :=
  x.1 * v.1 + x.2.1 * v.2.1 + x.2.2 * v.2.2

variable [NeZero a]

/-- The character with positive phase. -/
@[expose] def character (x : ZMod a) : ℂ := ZMod.stdAddChar x

/-- The unnormalized Fourier transform of the centered indicator. -/
@[expose] def spec (A : Finset (Cube a)) (v : Cube a) : ℂ :=
  if v = 0 then 0 else ∑ x ∈ A, character (dot x v)

/-- Centering removes the zero frequency. -/
@[simp] theorem spec_zero (A : Finset (Cube a)) : spec A 0 = 0 := by
  simp [spec]

end PolylogExtractors.Grid

end

/-! ## A fixed list of grid moves -/

section

namespace PolylogExtractors.Grid

/-- Three translations and all choices of axis, sign and third-coordinate shear. -/
abbrev GridMove := Fin 3 ⊕ (Bool × Bool × Fin 7)

/-- A carry digit is the carry plus three. -/
abbrev GridCarry := Fin 7 × Fin 7 × Fin 7

/-- The additional label is the identity. -/
abbrev GridLabel := Option (GridMove × GridCarry)

theorem card_gridLabel : Fintype.card GridLabel = 10634 := by
  simp only [GridLabel, GridMove, GridCarry, Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Ordinary representatives in the three coordinates. -/
@[expose] def gridCoord {a : ℕ} (x : Cube a) : ℕ × ℕ × ℕ :=
  (x.1.val, x.2.1.val, x.2.2.val)

/-- Decode a seven-valued digit as a shear coefficient between minus three and three. -/
@[expose] def signedDigit (k : Fin 7) : ℤ := (k.val : ℤ) - 3

/-- Encode each integer in `[−3,3]` by shifting its value up by three. -/
@[expose] def shearDigit (b : ℤ) : Fin 7 := ⟨(b + 3).toNat % 7, by omega⟩

theorem signed_shearDigit {b : ℤ} (hb : |b| ≤ 3) : signedDigit (shearDigit b) = b := by
  rw [abs_le] at hb
  unfold signedDigit shearDigit
  dsimp
  omega

/-- Interpret a grid move as a unit translation or a shear of the modular cube. -/
@[expose] def movePerm (a : ℕ) : GridMove → Equiv.Perm (Cube a)
  | .inl j => cubeShift a j
  | .inr (axis, pos, k) => cubeShear a axis pos (signedDigit k)

/-- Encode the signed horizontal shear coefficient as digit six or zero. -/
@[expose] def signDigit (pos : Bool) : Fin 7 := if pos then 6 else 0

theorem signed_signDigit (pos : Bool) : signedDigit (signDigit pos) = shearH pos := by
  cases pos <;> rfl

/-- Lift the value y + (k - 3)x by three side lengths. -/
@[expose] def liftedCoord (a x y : ℕ) (k : Fin 7) : ℕ :=
  y + k.val * x + 3 * (a - x)

theorem liftedCoord_int {a x : ℕ} (hx : x < a) (y : ℕ) (k : Fin 7) :
    (liftedCoord a x y k : ℤ) = y + signedDigit k * x + 3 * (a : ℤ) := by
  simp only [liftedCoord, signedDigit, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx.le,
    Nat.cast_ofNat]
  ring

theorem liftedCoord_mod {a : ℕ} [NeZero a] (x y : ZMod a) (k : Fin 7) :
    (liftedCoord a x.val y.val k : ZMod a) = y + signedDigit k * x := by
  rw [← Int.cast_natCast, liftedCoord_int x.val_lt]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self, mul_zero, add_zero]

theorem liftedCoord_lt {a x y : ℕ} (hx : x < a) (hy : y < a) (k : Fin 7) :
    liftedCoord a x y k < 7 * a := by
  have := Nat.mul_le_mul_right x (show k.val ≤ 6 by omega)
  unfold liftedCoord
  omega

/-- The three nonnegative coordinates before reduction modulo the side length. -/
@[expose] def gridRaw (a : ℕ) (m : GridMove) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match m with
  | .inl j =>
    if j.val = 0 then (x.1 + 3*a + 1, x.2.1 + 3*a, x.2.2 + 3*a)
    else if j.val = 1 then (x.1 + 3*a, x.2.1 + 3*a + 1, x.2.2 + 3*a)
    else (x.1 + 3*a, x.2.1 + 3*a, x.2.2 + 3*a + 1)
  | .inr (axis, pos, k) =>
    if axis then
      (x.1 + 3*a, liftedCoord a x.1 x.2.1 (signDigit pos), liftedCoord a x.1 x.2.2 k)
    else
      (liftedCoord a x.2.1 x.1 (signDigit pos), x.2.1 + 3*a, liftedCoord a x.2.1 x.2.2 k)

variable {a : ℕ} [NeZero a]

theorem gridRaw_lt (m : GridMove) (x : Cube a) :
    let z := gridRaw a m (gridCoord x)
    z.1 < 7*a ∧ z.2.1 < 7*a ∧ z.2.2 < 7*a := by
  have hx := x.1.val_lt
  have hy := x.2.1.val_lt
  have hz := x.2.2.val_lt
  rcases m with j | ⟨axis, pos, k⟩
  · dsimp [gridRaw, gridCoord]
    split_ifs <;> dsimp <;> omega
  · cases axis
    · exact ⟨liftedCoord_lt hy hx _, by dsimp [gridRaw, gridCoord]; omega, liftedCoord_lt hy hz _⟩
    · exact ⟨by dsimp [gridRaw, gridCoord]; omega, liftedCoord_lt hx hy _, liftedCoord_lt hx hz _⟩

theorem gridRaw_mod (m : GridMove) (x : Cube a) :
    let z := gridRaw a m (gridCoord x)
    ((z.1 : ZMod a), (z.2.1 : ZMod a), (z.2.2 : ZMod a)) = movePerm a m x := by
  rcases m with j | ⟨axis, pos, k⟩
  · dsimp [gridRaw, gridCoord, movePerm, cubeShift_apply, unitStep]
    split_ifs <;> simp [Prod.ext_iff]
  · cases axis <;> simp [gridRaw, gridCoord, movePerm, cubeShear, liftedCoord_mod,
      signed_signDigit]

end PolylogExtractors.Grid

end
