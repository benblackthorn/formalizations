module

public import ConductorDescent.SmallNorm.TernaryDeck

/-!
# Changes of coset coordinates

Within each coset one may move the origin of the cubic exponents
and rename the five cubic classes arbitrarily. The permutation
of actual fifth-root exponents is retained for later use.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

variable {H : ℕ → ℂ} {L M : List ℕ} {X : Multiset ℂ} {z w : ℂ} {x v : ℕ}

/-- Representatives of used cosets have distinct fifteenth powers. -/
@[expose]
def Distinct (L : List ℕ) (H : ℕ → ℂ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, H (x / 15) ^ 15 = H (y / 15) ^ 15 → x / 15 = y / 15

/-- An independent permutation of the five fifth-root exponents in each coset. -/
abbrev Ordering := ℕ → Equiv.Perm (Fin 5)

/-- The value of a symbol when the fifth-root exponents are given in order J. -/
@[expose]
noncomputable def chart (z w : ℂ) (H : ℕ → ℂ) (J : Ordering) (x : ℕ) : ℂ :=
  H (x / 15) * z ^ (J (x / 15) (tone x)).val * w ^ (x % 3)

/-- A coordinate system for the occupied labels. -/
@[expose]
def Frame (L : List ℕ) (X : Multiset ℂ) : Prop :=
  ∃ z w H J, IsPrimitiveRoot z 5 ∧ IsPrimitiveRoot w 3 ∧ Distinct L H ∧
    (L : Multiset ℕ).map (chart z w H J) = X

theorem Fits.frame (f : Fits H L X) : Frame L X := by
  refine ⟨_, _, H, fun _ => Equiv.refl _, root_primitive 5 (by decide),
    root_primitive 3 (by decide), ?_, f.eq⟩
  intro x hx y hy p
  exact (f.valid _ hx).symm.trans ((first_eq p).trans (f.valid _ hy))

/-- The least significant bit specifies the cubic generator. -/
@[expose]
def sExp (v : ℕ) := v % 2 + 1

/-- A four-bit field specifies a coset and the offset modulo three. -/
@[expose]
def origin (v c : ℕ) := (v >>> (1 + 11 * c)) % 16

/-- Express a new symbol in the original coordinates. -/
@[expose]
def move (v x : ℕ) :=
  let d := origin v (x / 15)
  15 * (d / 3) + 3 * (renamed v (x / 15) (tone x)).val +
    (d % 3 + sExp v * (x % 3)) % 3

theorem move_class (v x : ℕ) : move v x / 15 = origin v (x / 15) / 3 := by
  simp only [move]
  omega

/-- Phase representative after changing the coset and its cubic origin. -/
noncomputable def newPhase (w : ℂ) (H : ℕ → ℂ) (v c : ℕ) : ℂ :=
  H (origin v c / 3) * w ^ (origin v c % 3)

/-- Compose each encoded permutation with the exponent order of the selected coset. -/
noncomputable def newOrder (J : Ordering) (v : ℕ) : Ordering :=
  fun c => (shuffle v c).trans (J (origin v c / 3))

theorem move_symbol (hw : IsPrimitiveRoot w 3) (z : ℂ) (H : ℕ → ℂ) (J : Ordering) (v x : ℕ) :
    chart z w H J (move v x) =
      chart z (w ^ sExp v) (newPhase w H v) (newOrder J v) x := by
  rw [chart, move_class, show tone (move v x) = shuffle v (x / 15) (tone x) by
    exact tone_mk (Fin.isLt _) (Nat.mod_lt _ (by decide))]
  have mod : move v x % 3 = (origin v (x / 15) % 3 + sExp v * (x % 3)) % 3 := by
    simp only [move]
    omega
  rw [mod, mod_power hw, pow_add, pow_mul]
  simp only [chart, newPhase, newOrder, Equiv.trans_apply]
  ac_rfl

theorem move_root (hw : IsPrimitiveRoot w 3) (v : ℕ) :
    IsPrimitiveRoot (w ^ sExp v) 3 := by
  have three : ∀ i : Fin 2, Nat.Coprime (i.val + 1) 3 := by decide
  exact hw.pow_of_coprime _ (three ⟨_, Nat.mod_lt _ (by decide)⟩)

/-- All four available origins must have different class labels. -/
@[expose]
def different (v : ℕ) : Bool :=
  let c := fun i => origin v i / 3
  c 0 != c 1 && c 0 != c 2 && c 0 != c 3 &&
    c 1 != c 2 && c 1 != c 3 && c 2 != c 3

theorem different_inj (d : different v = true) {i j : ℕ} (hi : i < 4) (hj : j < 4)
    (eq : origin v i / 3 = origin v j / 3) : i = j := by
  simp only [different, Bool.and_eq_true, bne_iff_ne] at d
  interval_cases i <;> interval_cases j <;> first | rfl | grind

theorem newPhase_power (hw : IsPrimitiveRoot w 3) (H : ℕ → ℂ) (v c : ℕ) :
    newPhase w H v c ^ 15 = H (origin v c / 3) ^ 15 := by
  rw [newPhase, mul_pow, letter_of_dvd (by decide : 3 ∣ 15) (letter_pow hw.pow_eq_one), mul_one]

theorem move_distinct (hw : IsPrimitiveRoot w 3)
    (d : different v = true) (h : Distinct L H) (b : ∀ x ∈ M, x < 60)
    (included : ∀ x ∈ M, move v x ∈ L) :
    Distinct M (newPhase w H v) := by
  intro x hx y hy hxy
  have eq := h _ (included _ hx) _ (included _ hy)
  rw [move_class, move_class] at eq
  simp only [newPhase_power hw] at hxy
  exact different_inj d (by have := b x hx; omega) (by have := b y hy; omega) (eq hxy)

theorem Frame.change (f : Frame L X) (d : different v = true) (b : ∀ x ∈ M, x < 60)
    (p : (M.map (move v)).Perm L) : Frame M X := by
  obtain ⟨z, w, H, J, hz, hw, h, eq⟩ := f
  refine ⟨z, _, _, newOrder J v, hz, move_root hw v, move_distinct hw d h b
    (fun _ hx => p.mem_iff.mp (List.mem_map_of_mem hx)), ?_⟩
  rw [← eq, ← Multiset.coe_eq_coe.mpr p, ← Multiset.map_coe, Multiset.map_map]
  simp only [Function.comp_def, move_symbol hw]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
