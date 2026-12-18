module

public import ConductorDescent.Applications.RefinementSigns

/-!
# Reconstructing signed masks

The free choices occur simultaneously in one column of the
binary cube. A triangular induction identifies all coordinates
of that column with the proposed solution.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

variable {B : Batch} {p d : ℕ} {u v : ResidueWord}

theorem binary_parameters {w n m : ℕ} {M : ℕ → Lanes} {x : Word}
    (h : Satisfies w p n m M x) (hp : p < w)
    (hd : free w p (pivot w n m M) n ≤ d)
    (hf : ∀ j < n, coeff w p j (pivot w n m M j) = 0 → x j = 1 ∨ x j = -1) :
    ∃ o < 2 ^ d, ∀ i < n, score w p d (basis w n m d M i)
      (fun j => coeff w p o (signs w d j)) = x i := by
  let P := pivot w n m M
  obtain ⟨z, hz⟩ := assign w p n P x
  obtain ⟨o, ho, ht⟩ := covers_signs hp z d
  let y := fun j => coeff w p o (signs w d j)
  have ha : Assigned w p n P x y := by
    intro j hj hz'
    have hj' := lt_of_lt_of_le (free_lt hj hz') hd
    rw [show y (free w p P j) = _ from ht _ hj', hz _ hj hz']
    rcases hf j hj hz' with hx | hx
    · rw [show x j = 1 from hx]
      decide
    rw [show x j = -1 from hx]
    decide
  have hb (t : ℕ) (ht' : t ≤ n) : ∀ i < n,
      score w p d (back w n d P t i) y =
        if i + t < n then 0 else x i := by
    induction t with
    | zero =>
      intro i hi
      rw [back, score_blank, Nat.add_zero, ite_eq_left hi]
    | succ t ih =>
      intro i hi
      rw [back]
      by_cases hx : i = n - 1 - t
      · rw [ite_eq_left hx, ite_eq_right (show ¬i + (t + 1) < n by omega),
          score_select hp, ← hx]
        split
        · rename_i hh
          apply h.substitute hp hi (hit_bit.mp hh)
          intro l hl
          rw [ih (by omega) l hl]
          split <;> split <;> first | rfl | omega
        rename_i hh
        exact ha.unit hp hd hi (not_not.mp (mt hit_bit.mpr hh))
      rw [ite_eq_right hx, ih (by omega) i hi]
      split <;> split <;> first | rfl | omega
  refine ⟨o, ho, fun i hi => ?_⟩
  exact (hb n le_rfl i hi).trans (ite_eq_right (by omega))

theorem System.recover (h : System (B.row p) (B.code p) u v) (hp : p < B.width)
    (hw : within B d = DigitCheck.mask B.width) (he : unfilled B = 0) :
    ∃ o < 2 ^ d, ∀ i < 58, coeff B.width p o (samples B d i) = join u v i := by
  obtain ⟨o, ho, hx⟩ := binary_parameters (h.linear hp) hp (within_bound hp hw)
    (fun _ hj hf => h.on_free hp he hj hf)
  refine ⟨o, ho, fun i hi => ?_⟩
  rw [samples_score hp ho]
  exact hx i hi

end ConductorDescent.Refinement
