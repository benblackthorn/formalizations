module

public import ConductorDescent.SmallNorm.TernaryGroup
import ConductorDescent.SmallNorm.TernaryExclude

/-!
# Exclusion of the dense readings

At the common useful lag the directed pairs give one of the
three lists of exterior multiplicities. Apply the comparison
of the two lists to that lag alone.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases

open Boundary Finset Fin.CommRing

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k n i j : ℕ} {q : ℂ}
  {s : Fin 10}

private theorem two_count (c : Candidate A) (h : dense c.n) (ho : Odd k)
    (a : IsRow k A) (use : c.item.useful s) (size : classes c.n = 2)
    (ne : c.n ≠ 25) (r : n = 15 ∨ n = 5 ∧ c.n = 39) (ax : Axis q) :
    population A (c.e (lag s)) n q = (if c.n = 39 then 3 else 1) *
      (hit n q (c.H 0 / c.H 1) + hit n q (c.H 0 / c.H 1)⁻¹) := by
  have power : n = 5 ∨ n = 15 := by omega
  have data := group c h ho a s size
    (n := n) (by omega) q
  have f := diagonal c h ho a (i := 0) (by omega) power ax
  have g := diagonal c h ho a (i := 1) (by omega) power ax
  rw [Item.useful, ite_eq_right (show c.item.n ≠ 25 from ne)] at use
  rw [data, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, f, g, mul_zero, zero_add, add_zero, use.1, use.2,
    inv_div, mul_add]
  rfl

private theorem two_shape (c : Candidate A) (h : dense c.n) (ho : Odd k)
    (a : IsRow k A) (use : c.item.useful s) (size : classes c.n = 2) (ne : c.n ≠ 25) :
    Shape (population A (c.e (lag s))) := by
  have ax := axis c h ho a (i := 0) (j := 1) (by omega) (by omega) (by decide)
  by_cases test : c.n = 39
  · refine .inr (.inl ⟨_, ax, fun n hn q aq => ?_⟩)
    rw [two_count c h ho a use size ne (by omega) aq, ite_eq_left test]
  left
  constructor
  · intro q aq
    rw [two_count c h ho a use size ne (.inl rfl) aq, ite_eq_right test, one_mul]
    by_cases e : (c.H 0 / c.H 1) ^ 15 = q ^ 15
    · have other : ((c.H 0 / c.H 1)⁻¹) ^ 15 ≠ q ^ 15 := by rw [← e]; exact ax.apart.symm
      rw [hit_neg other, add_zero]
      exact hit_le _ _ _
    rw [hit_neg e, zero_add]
    exact hit_le _ _ _
  exact ⟨_, ax, by
    rw [two_count c h ho a use size ne (.inl rfl) ax, ite_eq_right test, one_mul,
      hit_self, hit_neg ax.apart.symm, add_zero]⟩

private theorem three_count (c : Candidate A) (h : dense c.n) (ho : Odd k)
    (a : IsRow k A) (use : c.item.threeClasses s i j) (test : c.n = 25)
    (ord : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) (power : n = 5 ∨ n = 15) (ax : Axis q) :
    population A (c.e (lag s)) n q = hit n q (c.H 0 / c.H i) + hit n q (c.H j / c.H 0) +
      3 * hit n q (c.H i / c.H j) + 2 * hit n q (c.H i / c.H j)⁻¹ := by
  have size : classes c.n = 3 := by rw [test]; decide
  have f := diagonal c h ho a (i := 0) (by omega) power ax
  have g := diagonal c h ho a (i := 1) (by omega) power ax
  have d := diagonal c h ho a (i := 2) (by omega) power ax
  rw [group c h ho a s size (by omega) q]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
    f, g, d, inv_div]
  rcases ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    obtain ⟨x, y, z, u, v, w⟩ := use
    rw [x, y, z, u, v, w]
    ring

private theorem three_shape (c : Candidate A) (h : dense c.n) (ho : Odd k)
    (a : IsRow k A) (use : c.item.threeClasses s i j) (test : c.n = 25)
    (ord : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) : Shape (population A (c.e (lag s))) := by
  have size : classes c.n = 3 := by rw [test]; decide
  have hi : i < classes c.n := by omega
  have hj : j < classes c.n := by omega
  have h0 := classes_pos c.n
  refine .inr (.inr ⟨_, _, _, axis c h ho a h0 hi (by omega), axis c h ho a hj h0 (by omega),
    axis c h ho a hi hj (by omega), ?_, fun n r q ax => three_count c h ho a use test ord r ax⟩)
  have zero := unit c h ho a h0
  have left := unit c h ho a hi
  have right := unit c h ho a hj
  field_simp

theorem at_site (c : Candidate A) (h : dense c.n) (ho : Odd k) (a : IsRow k A)
    (use : c.item.useful s) : Shape (population A (c.e (lag s))) := by
  by_cases test : c.n = 25
  · rw [Item.useful, ite_eq_left (show c.item.n = 25 from test)] at use
    rcases use with u | u
    · exact three_shape c h ho a u test (.inl ⟨rfl, rfl⟩)
    exact three_shape c h ho a u test (.inr ⟨rfl, rfl⟩)
  have size : classes c.n = 2 := by
    simp [dense] at h
    rcases h with e | e | e | e <;> first | contradiction | rw [e]; decide
  exact two_shape c h ho a use size test

theorem exclude_dense (ho : Odd k) (a : IsRow k A) (b : IsRow k B) (u : Uniform A B)
    (c : Candidate A) (d : Candidate B) (vc : c.item.retained = true)
    (vd : d.item.retained = true) (p : dense c.n) (q : dense d.n) : False := by
  obtain ⟨j, eq⟩ := c.clock.same d.clock
  obtain ⟨i, ci, di⟩ := common_site (Item.abundant vc p) (Item.abundant vd q) j
  have dc := at_site c p ho a ci
  have dd := at_site d q ho b di
  rw [← eq] at dd
  exact exclude dc dd (paired u (c.clock.off i))

end ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases
