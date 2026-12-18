module

public import ConductorDescent.Interval.TriangleBounds
public import ConductorDescent.SmallNorm.CosetWeights

/-!
# Testing a union of full triangles
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem rotate (bal : Triangles.Balanced X) :
    X.map (fun z => z * root 3) = X := by
  have hw := root_primitive 3 (by decide)
  have nz := hw.ne_zero (by decide)
  ext z
  obtain ⟨x, rfl⟩ : ∃ x, x * root 3 = z := ⟨z / root 3,div_mul_cancel₀ z nz⟩
  rw [Multiset.count_map_eq_count' _ _ (fun _ _ e => mul_right_cancel₀ nz e)]
  exact bal _ _ (by rw [mul_pow, hw.pow_eq_one, mul_one])

theorem weighted (bal : Triangles.Balanced X) {f : ℂ → ℂ}
    (eq : ∀ z, f (z * root 3) = f z * root 3) : (X.map f).sum = 0 := by
  have tw : (X.map f).sum * root 3 = (X.map f).sum := by
    calc
      _ = (X.map (fun z => f z * root 3)).sum := by
        clear bal
        induction X using Multiset.induction_on with
        | empty => simp
        | cons z X ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
          exact congrArg (_ + ·) ih
      _ = ((X.map (fun z => z * root 3)).map f).sum := by
        simp only [Multiset.map_map, Function.comp_def, eq]
      _ = _ := by rw [rotate bal]
  by_contra ne
  exact (root_primitive 3 (by decide)).ne_one (by decide)
    (mul_left_cancel₀ ne (tw.trans (mul_one _).symm))

theorem base_zero (bal : Triangles.Balanced X) :
    (X.map (fun z => if z ^ 105 = 1 then z else 0)).sum = 0 := by
  apply weighted bal
  have hw := letter_of_dvd (by decide : 3 ∣ 105) (root_primitive 3 (by decide)).pow_eq_one
  intro z
  rw [mul_pow, show root 3 ^ 105 = 1 from hw, mul_one, ite_mul, zero_mul]

theorem evaluate {R : Type*} [AddCommGroup R] {W : ℂ → R} (test : CosetWeight W)
    (zero : (X.map (fun z => if z ^ 105 = 1 then z else 0)).sum = 0) :
    (X.map W).sum = 0 := by
  let Y := X.filter (fun z => z ^ 105 = 1)
  have eq : Y.sum = (X.map (fun z => if z ^ 105 = 1 then z else 0)).sum ∧
      (Y.map W).sum = (X.map W).sum := by
    unfold Y
    clear zero
    induction X using Multiset.induction_on with
    | empty => simp
    | cons z X ih =>
      by_cases hz : z ^ 105 = 1 <;> simp [hz, ih.1, ih.2, test.1]
  rw [← eq.2]
  exact test.base (fun _ hz => (Multiset.mem_filter.mp hz).2) (eq.1.trans zero)

end ConductorDescent.Interval.Small.EightSites
