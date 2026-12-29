module

import Cyc22CenteredInversion
public import Cyc22CapWave
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The given primitive transform: no nontrivial constant character or off-zero leakage. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem wave_unity {q : C22ProjectiveRoot} {t : F} (ht : t ≠ 0) : capWave q t ≠ 1 := by
  intro e
  let B : Signal := fun x => (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0)
  have h (r : F) : ft q B r = 1 - capWave q r := by
    rw [ft_wave]
    simp only [B, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_zero,
      capWave_zero, mul_one]
  have w : Within {0, 1} B := by
    intro x hx
    by_contra n
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
    exact hx (by simp [B, n.1, n.2])
  have z : Zeros {t, 0} (ft q B) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [h, e, sub_self]
    · rw [h, capWave_zero, sub_self]
  have hd : ({0, 1} : Keys).card ≤ ({t, 0} : Keys).card := by
    have n : (0 : F) ∉ ({1} : Keys) := by simp
    have m : t ∉ ({0} : Keys) := by simpa using ht
    rw [Finset.card_insert_of_notMem n, Finset.card_insert_of_notMem m,
      Finset.card_singleton, Finset.card_singleton]
  have d : B = 0 := prime_cut w z hd
  have y : B 0 = 0 := congrFun d 0
  simp [B] at y

theorem flat_zero (q : C22ProjectiveRoot) (c : ℂ) {t : F} (ht : t ≠ 0) :
    ft q (fun _ => c) t = 0 := by
  rw [ft_wave]
  have h : capWave q t * (∑ x : F, c * capWave q (t * x)) =
      ∑ x : F, c * capWave q (t * x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun x _ => x + 1)
    · exact fun _ _ => Finset.mem_univ _
    · exact fun _ _ _ _ e => add_right_cancel e
    · exact fun x _ => ⟨x - 1, Finset.mem_univ _, sub_add_cancel _ _⟩
    · intro x _
      rw [mul_add, mul_one, capWave_add]
      ring
  exact (mul_eq_zero.mp (show (capWave q t - 1) *
    (∑ x : F, c * capWave q (t * x)) = 0 by rw [sub_mul, one_mul, h, sub_self])).resolve_left
      (sub_ne_zero.mpr (wave_unity ht))

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_difference

theorem flat_only {q : C22ProjectiveRoot} {A : Signal}
    (h : ∀ t : F, t ≠ 0 → ft q A t = 0) : ∀ x : F, A x = A 0 := by
  let B : Signal := A - (fun _ => A 0)
  have w : Within ({0} : Keys)ᶜ B := by
    intro x hx
    rw [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hx (sub_self _)
  have z : Zeros ({0} : Keys)ᶜ (ft q B) := by
    intro x hx
    rw [Finset.mem_compl, Finset.mem_singleton] at hx
    dsimp only [B]
    rw [ft_difference, h x hx, flat_zero q _ hx, sub_zero]
  have e := prime_cut w z le_rfl
  exact fun x => sub_eq_zero.mp (show A x - A 0 = 0 from congrFun e x)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
