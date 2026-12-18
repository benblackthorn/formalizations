module

public import ConductorDescent.SmallNorm.TernaryCoordinates
import Mathlib.Data.Fintype.Perm

/-!
# Ordering the fifth roots in the occupied cosets

Set the first fifth-root label in every coset to exponent zero.
In one specified coset set the second label to exponent one by
choosing the fifth-root generator. The remaining permutations
can be indexed in the deck by small integers.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

variable {H : ℕ → ℂ} {L : List ℕ} {z w : ℂ}

private noncomputable def row (d : Fin 120) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (entry d) (Finite.injective_iff_bijective.mp (entry_inj d))

theorem deck_complete (p : Equiv.Perm (Fin 5)) : ∃ d : Fin 120, ∀ i, entry d i = p i := by
  have distinct : ∀ i j : Fin 120, (∀ x, entry i x = entry j x) → i = j := by decide +kernel
  have inj : Function.Injective row := by
    intro i j eq
    apply distinct
    intro x
    simpa only [row, Equiv.ofBijective_apply] using congrArg
      (fun u : Equiv.Perm (Fin 5) => u x) eq
  have card : Fintype.card (Fin 120) = Fintype.card (Equiv.Perm (Fin 5)) := by
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    rfl
  obtain ⟨d, rfl⟩ := ((Fintype.bijective_iff_injective_and_card row).mpr ⟨inj, card⟩).2 p
  exact ⟨d, fun _ => rfl⟩

theorem deck_zero (p : Equiv.Perm (Fin 5)) (a : p 0 = 0) :
    ∃ d : Fin 120, d.val < 24 ∧ ∀ i, entry d i = p i := by
  obtain ⟨d, eq⟩ := deck_complete p
  have low : ∀ i : Fin 120, entry i 0 = 0 → i.val < 24 := by decide +kernel
  exact ⟨d, low d ((eq 0).trans a), eq⟩

theorem deck_two (p : Equiv.Perm (Fin 5)) (a : p 0 = 0) (b : p 1 = 1) :
    ∃ d : Fin 120, d.val < 6 ∧ ∀ i, entry d i = p i := by
  obtain ⟨d, eq⟩ := deck_complete p
  have low : ∀ i : Fin 120, entry i 0 = 0 → entry i 1 = 1 → i.val < 6 := by decide +kernel
  exact ⟨d, low d ((eq 0).trans a) ((eq 1).trans b), eq⟩

private theorem primitive (hz : IsPrimitiveRoot z 5) (hw : w ^ 5 = 1) (ne : w ≠ 1) :
    IsPrimitiveRoot w 5 := by
  obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one hw
  apply hz.pow_of_coprime
  have nz : i ≠ 0 := fun h => ne (by rw [h, pow_zero])
  have pos := Nat.pos_of_ne_zero nz
  interval_cases i <;> decide

theorem orderings (hz : IsPrimitiveRoot z 5) (J : Ordering) (c : ℕ) :
    ∃ (y : ℂ) (W : ℕ → Fin 5 → Fin 5), IsPrimitiveRoot y 5 ∧
      (∀ a, W a 0 = (0 : Fin 5)) ∧ W c 1 = 1 ∧
      (∀ a i, z ^ (J a 0).val * y ^ (W a i).val = z ^ (J a i).val) ∧
      (∀ a, Function.Bijective (W a)) := by
  let q (a : ℕ) (i : Fin 5) := z ^ (J a i).val / z ^ (J a 0).val
  have nz (a : ℕ) := pow_ne_zero (J a 0).val (hz.ne_zero (by decide))
  have root (a : ℕ) (i : Fin 5) : q a i ^ 5 = 1 := by
    dsimp only [q]
    rw [div_pow, letter_pow hz.pow_eq_one, letter_pow hz.pow_eq_one, div_one]
  have inj (a : ℕ) : Function.Injective (q a) := by
    intro i j h
    have e := (div_left_inj₀ (nz a)).mp h
    exact (J a).injective (Fin.ext (hz.pow_inj (J a i).isLt (J a j).isLt e))
  have unit (a : ℕ) : q a 0 = 1 := div_self (nz a)
  have n : q c 1 ≠ 1 := fun eq => (by decide : (1 : Fin 5) ≠ 0) (inj c (eq.trans (unit c).symm))
  have hy := primitive hz (root c 1) n
  have ex (a : ℕ) (i : Fin 5) : ∃ j : Fin 5, q c 1 ^ j.val = q a i := by
    obtain ⟨j, hj, eq⟩ := hy.eq_pow_of_pow_eq_one (root a i)
    exact ⟨⟨j, hj⟩, eq⟩
  choose W hw using ex
  refine ⟨q c 1, W, hy, ?_, ?_, ?_, ?_⟩
  · intro a
    exact Fin.ext (hy.pow_inj (W a 0).isLt (by decide)
      ((hw a 0).trans ((unit a).trans (pow_zero _).symm)))
  · exact Fin.ext (hy.pow_inj (W c 1).isLt (by decide) ((hw c 1).trans (pow_one _).symm))
  · intro a i
    rw [hw]
    dsimp only [q]
    rw [mul_div_cancel₀ _ (nz a)]
  intro a
  apply Finite.injective_iff_bijective.mp
  exact fun i j h => inj a (by rw [← hw a i, ← hw a j, h])

theorem reframe (hz : IsPrimitiveRoot z 5) (J : Ordering) (c : ℕ) (w : ℂ)
    (distinct : Distinct L H) :
    ∃ (y : ℂ) (K : ℕ → ℂ) (W : Ordering), IsPrimitiveRoot y 5 ∧ Distinct L K ∧
      (∀ a, W a 0 = 0) ∧ W c 1 = 1 ∧ chart z w H J = chart y w K W := by
  obtain ⟨y, W, hy, u, v, h, good⟩ := orderings hz J c
  let K (a : ℕ) := H a * z ^ (J a 0).val
  have p (a : ℕ) : K a ^ 15 = H a ^ 15 := by
    dsimp only [K]
    rw [mul_pow, letter_of_dvd (by decide : 5 ∣ 15) (letter_pow hz.pow_eq_one), mul_one]
  refine ⟨y, K, fun a => Equiv.ofBijective (W a) (good a), hy, ?_, u, v, ?_⟩
  · intro x hx y hy eq
    rw [p, p] at eq
    exact distinct _ hx _ hy eq
  funext x
  simp only [chart, K, Equiv.ofBijective_apply, mul_assoc (H _) _ (y ^ _), h]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
