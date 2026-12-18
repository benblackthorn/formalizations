module

public import ConductorDescent.Interval.Small.Charges
public import ConductorDescent.Interval.LabelsAlign

/-!
# A lone difference at a mark would cost twenty-five
-/

public section

namespace ConductorDescent.Interval.Small.Signs

open Boundary Finset Labels
open scoped Classical

universe u

variable {k j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {χ : G → ℤ} {z w : ℂ}

local notation "Idx" => Option (Fin 2)

variable (P : Marked k 5 (Fin 2) A) (Q : Marked k 5 (Fin 2) B)
variable [Group G]

private theorem character (h : Balanced χ) :
    ∃ π : G →* Multiplicative (ZMod 2), ∀ x y, π x = π y → χ x = χ y := by
  let f := fun x => if χ x = 1 then (0 : ZMod 2) else 1
  have law (x y) : f (x * y) = f x + f y := by
    have e := h.mul x y
    unfold f
    rcases h.sign x with ax | ax <;> rcases h.sign y with ay | ay <;>
      rcases h.sign (x * y) with az | az <;> rw [az, ax, ay] <;>
      rw [ax, az, ay] at e <;> first | exact absurd e (by decide) | decide
  let π : G →* Multiplicative (ZMod 2) :=
    ⟨⟨fun x => Multiplicative.ofAdd (f x), by simp [f, h.one]⟩,
      fun x y => congrArg Multiplicative.ofAdd (law x y)⟩
  refine ⟨π, fun x y e => ?_⟩
  have eq : f x = f y := congrArg Multiplicative.toAdd e
  unfold f at eq
  rcases h.sign x with ax | ax <;> rcases h.sign y with ay | ay <;>
    rw [ax, ay] at eq ⊢ <;> exact absurd eq (by decide)

theorem energy (h : Balanced χ) (n : Fintype.card G = 14)
    (l : IsRow k A) (r : IsRow k B) (da : Distinct P) (db : Distinct Q)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 5 (correctedList A B t)) :
    charge P χ none ^ 2 + (charge P χ (some 0) ^ 2 + charge P χ (some 1) ^ 2) +
      (charge Q χ none ^ 2 + (charge Q χ (some 0) ^ 2 + charge Q χ (some 1) ^ 2)) = 20 := by
  have e := identity h n P.hk l r cyc 1
  rw [one_pow, diagonal P h n l da, diagonal Q h n r db, squares P l da, squares Q r db,
    ite_eq_left rfl] at e
  exact e.trans (by decide)

private theorem concentrated (h : Balanced χ) (l : IsRow k A) (r : IsRow k B)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 5 (correctedList A B t))
    {i : Fin 2} (lone : LoneMark P.code Q.code i) : charge P χ (some i) ^ 2 = 25 := by
  obtain ⟨π, eq⟩ := character h
  let a := P.slots.place i ⟨1, one_pow 5⟩
  have fixed (x) (hx : x ∈ P.slots.sites (some i)) : χ x = χ a := by
    apply eq
    have b := P.slots.place_unique (P.slots.mem_sites.mp hx)
      (z := ⟨_, P.slots.alphabet x⟩) rfl
    exact (congrArg π b.symm).trans (Labels.aligned P Q π (by decide) l r cyc lone _ _)
  have size : (P.slots.sites (some i)).card = 5 := by
    simpa using P.slots.card_sites (by decide) (some i)
  rw [charge, sum_congr rfl fixed, sum_const, size, nsmul_eq_mul]
  rcases h.sign a with val | val <;> rw [val] <;> decide

theorem no_single (h : Balanced χ) (n : Fintype.card G = 14)
    (l : IsRow k A) (r : IsRow k B) (da : Distinct P) (db : Distinct Q)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 5 (correctedList A B t)) (i : Fin 2) :
    ¬ LoneMark P.code Q.code i := by
  intro lone
  have e := energy P Q h n l r da db cyc
  have c := concentrated P Q h l r cyc lone
  have np := sq_nonneg (charge P χ none)
  have nz := sq_nonneg (charge P χ (some 0))
  have nu := sq_nonneg (charge P χ (some 1))
  have mq := sq_nonneg (charge Q χ none)
  have mz := sq_nonneg (charge Q χ (some 0))
  have mu := sq_nonneg (charge Q χ (some 1))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at c <;> omega

end ConductorDescent.Interval.Small.Signs
