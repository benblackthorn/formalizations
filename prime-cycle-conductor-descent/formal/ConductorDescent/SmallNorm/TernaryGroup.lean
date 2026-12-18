module

public import ConductorDescent.SmallNorm.TernaryCommon
public import ConductorDescent.SmallNorm.TernaryDirections

/-!
# Grouping product counts by directed pairs

In templates 25 and 39 every cubic exponent is zero. Fifth
powers then depend only on the classes. Fifteenth powers depend
only on the classes in all four dense templates.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases

open Boundary Finset Fin.CommRing

universe u

variable {G : Type u} [Group G] {A : G → ℂ} {k n m i j : ℕ} {q : ℂ}

theorem class_small (c : Candidate A) (h : dense c.n) (s : Fin 11) :
    c.item.classAt s < classes c.n := by
  rw [Item.classAt, Item.atSite, c.sites]
  exact c.class_lt (.inr h) _

theorem unit (c : Candidate A) (h : dense c.n) (ho : Odd k)
    (a : IsRow k A) (hi : i < classes c.n) : c.H i ≠ 0 :=
  letter_ne_zero ((by decide : Odd 15).mul ho).pos.ne' (c.member (.inr h) a hi)

theorem axis (c : Candidate A) (h : dense c.n) (ho : Odd k) (a : IsRow k A)
    (hi : i < classes c.n) (hj : j < classes c.n) (ne : i ≠ j) :
    Axis (c.H i / c.H j) := by
  obtain ⟨e, f⟩ := c.ratio (.inr h) ho a hi hj ne
  exact axis_of_odd ((by decide : Odd 15).mul ho) e f

theorem diagonal (c : Candidate A) (h : dense c.n) (ho : Odd k)
    (a : IsRow k A) (hi : i < classes c.n) (r : n = 5 ∨ n = 15) (ax : Axis q) :
    hit n q (c.H i / c.H i) = 0 := by
  rw [div_self (unit c h ho a hi)]
  apply hit_neg
  rw [one_pow]
  rcases r with rfl | rfl
  · intro e
    apply ax.far
    rw [show 15 = 5 * 3 from rfl, pow_mul, ← e, one_pow]
  exact ax.far.symm

private theorem site_power (c : Candidate A) (s : Fin 11)
    (r : n = 15 ∨ n = 5 ∧ (c.n = 25 ∨ c.n = 39)) :
    fromSite c.e c.x A s ^ n = c.H (c.item.classAt s) ^ n := by
  rw [c.site_eq, Item.classAt]
  rcases r with rfl | ⟨rfl, h⟩
  · exact symbol_power c.fifth c.third _ _
  have no_cubic : c.item.atSite s % 3 = 0 := by
    have check : ∀ i : Fin 11, label 25 i % 3 = 0 ∧ label 39 i % 3 = 0 := by decide +kernel
    rw [Item.atSite, c.sites, valueAt, tuned_cube]
    change label c.n _ % 3 = 0
    rcases h with e | e
    · rw [e]
      exact (check _).1
    rw [e]
    exact (check _).2
  rw [symbol, no_cubic, pow_zero, mul_one, mul_pow, letter_pow c.fifth.pow_eq_one, mul_one]

private theorem pick (M : ℕ → ℕ → ℕ) (hi : i < m) (hj : j < m) :
    M i j = ∑ u : Fin m, ∑ v : Fin m,
      (if i = u.val ∧ j = v.val then 1 else 0) * M u.val v.val := by
  rw [sum_eq_single (⟨i, hi⟩ : Fin m)]
  · rw [sum_eq_single (⟨j, hj⟩ : Fin m)]
    · simp
    · intro v _ ne
      simp [show j ≠ v.val from fun e => ne (Fin.ext e.symm)]
    simp
  · intro u _ ne
    simp [show i ≠ u.val from fun e => ne (Fin.ext e.symm)]
  simp

private theorem gather (x : Item) (s : Fin 10) (M : ℕ → ℕ → ℕ)
    (low : ∀ t, x.classAt t < m) :
    (∑ t, M (x.classAt t) (x.classAt (t + lag s))) =
      ∑ u : Fin m, ∑ v : Fin m, x.arrows s u.val v.val * M u.val v.val := by
  simp_rw [pick M (low _) (low _)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [Item.arrows, sum_mul]

variable [Fintype G]

theorem group (c : Candidate A) (h : dense c.n) (ho : Odd k)
    (a : IsRow k A) (s : Fin 10) (size : classes c.n = m)
    (r : n = 15 ∨ n = 5 ∧ (c.n = 25 ∨ c.n = 39)) (q : ℂ) :
    population A (c.e (lag s)) n q =
      ∑ i : Fin m, ∑ j : Fin m, c.item.arrows s i.val j.val *
        hit n q (c.H i.val / c.H j.val) := by
  have low (t : Fin 11) : c.item.classAt t < m := size ▸ class_small c h t
  rw [← gather c.item s (fun i j => hit n q (c.H i / c.H j)) low, population,
    ← Equiv.sum_comp (c.e.trans (Equiv.mulLeft c.x))]
  apply sum_congr rfl
  intro t _
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, mul_assoc, ← c.clock.add]
  rw [star_eq_inv ho.pos.ne' (a _), ← div_eq_mul_inv]
  change hit n q (fromSite c.e c.x A t / fromSite c.e c.x A (t + lag s)) = _
  rw [hit, hit, div_pow, div_pow, site_power c t r, site_power c _ r]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases
