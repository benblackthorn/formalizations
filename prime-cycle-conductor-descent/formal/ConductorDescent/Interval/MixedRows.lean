module

public import ConductorDescent.Interval.MixedTable
public import ConductorDescent.Interval.TernaryLists
import ConductorDescent.Interval.TernaryRows
import ConductorDescent.Interval.Eight
import ConductorDescent.Boundary.Roots

/-!
# Mixed rows and their ternary projections

The lift index selects two different rows from the table. Each row
then has sixteen placements. Projection recovers both placements,
and undoing the first placement recovers the lift index.
-/

public section

namespace ConductorDescent.Interval.Mixed

open Boundary

/-- Exchange and common power index. -/
abbrev Lift := Bool × Fin 4

/-- Independent choices of orientation and origin. -/
abbrev Positions := Placement × Placement

/-- Evaluate a row of exponents. -/
@[expose]
noncomputable def base (ξ : ℂ) (b : Bool) (j : Fin 4) : Row :=
  fun x => ξ ^ (code b j x.toAdd).val

/-- Place the two prescribed rows independently. -/
@[expose]
noncomputable def pair (ξ : ℂ) (u : Lift) (v : Positions) : CyclicPair 8 :=
  (place v.1 (base ξ u.1 u.2), place v.2 (base ξ (!u.1) u.2))

/-- The mixed list, indexed by the eight lifts and the two placements. -/
@[expose]
noncomputable def orbit (ξ : ℂ) : Set (CyclicPair 8) :=
  Set.range fun x : Lift × Positions => pair ξ x.1 x.2

/-- The repeated ternary pair with the same placements. -/
@[expose]
noncomputable def imagePair (ω : ℂ) (v : Positions) : CyclicPair 8 :=
  (Ternary.place ω Ternary.repeated Ternary.reversed v.1.1 v.1.2,
    Ternary.place ω Ternary.repeated Ternary.reversed v.2.1 v.2.2)

variable {k : ℕ} {ξ ω : ℂ}

theorem base_letters (h : IsPrimitiveRoot ξ 15) (b : Bool) (j : Fin 4) :
    IsRow 15 (base ξ b j) := fun _ => letter_pow h.pow_eq_one

/-- The entry of a placed row is given by its placed exponent. -/
theorem placed_value (h : IsPrimitiveRoot ξ 15) (b : Bool) (j : Fin 4)
    (i : Placement) (x : CyclicTime 8) :
    place i (base ξ b j) x = ξ ^ (recode i (code b j) x.toAdd).val := by
  rcases i with ⟨a, t⟩
  cases a
  · rfl
  · let y := (x * Multiplicative.ofAdd (α := ZMod 8) t)⁻¹
    let e := code b j y.toAdd
    change star (ξ ^ e.val) = ξ ^ (-e).val
    have letter : ξ ^ e.val ∈ roots 15 := letter_pow h.pow_eq_one
    rw [star_eq_inv (by decide : 15 ≠ 0) letter, eq_comm,
      ← mul_eq_one_iff_eq_inv₀ (letter_ne_zero (by decide : 15 ≠ 0) letter),
      ← pow_add, ← pow_mod_orderOf ξ, ← h.eq_orderOf, ← Fin.val_add, neg_add_cancel]
    exact pow_zero ξ

/-- Each starting row comes from the printed pair by a common power,
an adjoint and a translation. -/
theorem base_origin (h : IsPrimitiveRoot ξ 15) (b : Bool) (j : Fin 4) :
    base ξ b j = place (true, origin b j)
      (fun x => eightRow ξ (if b then Eight.right else Eight.left) x ^ (2 ^ j.val)) := by
  funext x
  let d := (if b then Eight.right else Eight.left) (-(Fin.add x.toAdd (origin b j)))
  change ξ ^ (code b j x.toAdd).val = star ((ξ ^ d) ^ (2 ^ j.val))
  have letter : (ξ ^ d) ^ (2 ^ j.val) ∈ roots 15 := letter_pow (letter_pow h.pow_eq_one)
  rw [star_eq_inv (by decide : 15 ≠ 0) letter,
    ← mul_eq_one_iff_eq_inv₀ (letter_ne_zero (by decide : 15 ≠ 0) letter),
    ← pow_mul, ← pow_add, ← pow_mod_orderOf ξ, ← h.eq_orderOf]
  exact (congrArg (ξ ^ ·) (code_origin b j x.toAdd)).trans (pow_zero ξ)

/-- The projection of each base row is the same repeated ternary word. -/
private theorem base_project (h : IsPrimitiveRoot ξ 15) (hk : 0 < k) (dv : 15 ∣ k)
    (b : Bool) (j : Fin 4) :
    primaryProjection k 3 ∘ base ξ b j = Ternary.row (ξ ^ 5) Ternary.repeated := by
  funext x
  rw [Function.comp_apply, Eight.project_fifteen hk dv (base_letters h b j x)]
  unfold base Ternary.row
  rw [← pow_mul, ← pow_mod_orderOf ξ, ← h.eq_orderOf]
  exact (congrArg (ξ ^ ·) (code_projection b j x.toAdd)).trans (pow_mul ξ 5 _)

private theorem project_place (h : IsPrimitiveRoot ξ 15) (hk : 0 < k) (dv : 15 ∣ k)
    (b : Bool) (j : Fin 4) (i : Placement) :
    primaryProjection k 3 ∘ place i (base ξ b j) =
      Ternary.place (ξ ^ 5) Ternary.repeated Ternary.reversed i.1 i.2 := by
  have hp : IsPrimitiveRoot (ξ ^ 5) 3 := h.pow (by decide) rfl
  have commute : primaryProjection k 3 ∘ place i (base ξ b j) =
      place i (primaryProjection k 3 ∘ base ξ b j) := place_power i _ _
  rw [commute, base_project h hk dv]
  rcases i with ⟨a, t⟩
  cases a
  · rfl
  · have eq := Ternary.adjoint_repeated hp
    change _ = fun x => Ternary.row (ξ ^ 5) Ternary.reversed
      (x * Multiplicative.ofAdd (α := ZMod 8) t)
    rw [eq]
    rfl

/-- Projection forgets precisely the lift index on this list. -/
theorem project_pair (h : IsPrimitiveRoot ξ 15) (hk : 0 < k) (dv : 15 ∣ k)
    (u : Lift) (v : Positions) : projectAtEight k (pair ξ u v) = imagePair (ξ ^ 5) v :=
  Prod.ext (project_place h hk dv u.1 u.2 v.1) (project_place h hk dv (!u.1) u.2 v.2)

/-- The two projected rows determine their placements. -/
theorem image_injective (h : IsPrimitiveRoot ω 3) : Function.Injective (imagePair ω) :=
  fun _ _ e => Prod.ext (Ternary.repeated_injective h (congrArg Prod.fst e))
    (Ternary.repeated_injective h (congrArg Prod.snd e))

/-- All 2048 indices in the list give different ordered pairs. -/
theorem pair_injective (h : IsPrimitiveRoot ξ 15) :
    Function.Injective (fun x : Lift × Positions => pair ξ x.1 x.2) := by
  rintro ⟨⟨a, i⟩, u⟩ ⟨⟨b, j⟩, v⟩ eq
  have proj := congrArg (projectAtEight 15) eq
  dsimp only at proj
  rw [project_pair h (by decide) (dvd_refl _), project_pair h (by decide) (dvd_refl _)] at proj
  obtain rfl := image_injective (h.pow (by decide) rfl : IsPrimitiveRoot (ξ ^ 5) 3) proj
  have rows : base ξ a i = base ξ b j := place_injective u.1 (congrArg Prod.fst eq)
  have entries (x : Fin 8) : code a i x = code b j x :=
    Fin.ext (h.pow_inj (Fin.isLt _) (Fin.isLt _) (congrFun rows (Multiplicative.ofAdd x)))
  obtain ⟨rfl, rfl⟩ := code_unique a b i j (entries 0) (entries 1)
  rfl

end ConductorDescent.Interval.Mixed
