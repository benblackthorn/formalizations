module

public import PolynomialSums
import PSRare
import PSFurtherResults

/-! Weak approximation of the balanced cubic x₀ + x₁x₂x₃. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private theorem cubic_coeffs (m : ℕ) :
    ∃ f : Coeff (m + 4) 3,
      (∀ x, eval f x = x 0 + x 1 * (x 2 * x 3)) ∧
      (∃ u : Term (m + 4) 3, u.val.card = 3 ∧ f u = 1) ∧
      ∀ x, eval f (x + Pi.single 0 1) = eval f x + 1 := by
  have two := Nat.mod_eq_of_lt (by omega : 2 < m + 4)
  have three := Nat.mod_eq_of_lt (by omega : 3 < m + 4)
  have h12 : (1 : Fin (m + 4)) ≠ 2 := by simp [Fin.ext_iff, two]
  have h13 : (1 : Fin (m + 4)) ≠ 3 := by simp [Fin.ext_iff, three]
  have h23 : (2 : Fin (m + 4)) ≠ 3 := by simp [Fin.ext_iff, two, three]
  have card : ({1, 2, 3} : Finset (Fin (m + 4))).card = 3 := by simp [h12, h13, h23]
  let linear : Term (m + 4) 3 := ⟨{0}, by simp⟩
  let cubic : Term (m + 4) 3 := ⟨{1, 2, 3}, card.le⟩
  let f : Coeff (m + 4) 3 := Pi.single linear 1 + Pi.single cubic 1
  have formula (x : V (m + 4)) : eval f x = x 0 + x 1 * (x 2 * x 3) := by
    simp [f, eval, Pi.single_apply, add_mul, Finset.sum_add_distrib, linear, cubic,
      mon, h12, h13, h23]
  refine ⟨f, formula, ⟨cubic, card, ?_⟩, ?_⟩
  · have ne : cubic ≠ linear := by
      intro h
      have eq := congrArg (fun u : Term (m + 4) 3 => u.val.card) h
      simp [linear, cubic, card] at eq
    simp [f, Pi.single_eq_of_ne ne]
  · intro x
    have h20 : (2 : Fin (m + 4)) ≠ 0 := by simp [Fin.ext_iff, two]
    have h30 : (3 : Fin (m + 4)) ≠ 0 := by simp [Fin.ext_iff, three]
    simp [formula, h20, h30, add_right_comm]

private theorem balanced {n : ℕ} {f : Coeff n 3} {e : V n}
    (flip : ∀ x, eval f (x + e) = eval f x + 1) (a : F) :
    Nat.card {x // eval f x = a} * 2 = 2 ^ n := by
  have exchange : Fintype.card {x // eval f x = a} = Fintype.card {x // eval f x ≠ a} := by
    refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.addRight e) ?_)
    intro x
    rw [Equiv.coe_addRight, flip]
    exact (show ∀ u v : F, u = v ↔ u + 1 ≠ v by decide) _ _
  have size : Fintype.card (V n) = 2 ^ n := by rw [← Finset.card_univ, cube_size]
  rw [Fintype.card_subtype_compl, size] at exchange
  rw [Nat.card_eq_fintype_card]
  omega

private theorem correct_pair {n s : ℕ} {f : Coeff n 3} {e : V n} {P : Program n s}
    (flip : ∀ x, eval f (x + e) = eval f x + 1)
    (error : programError (eval f) P ≤ 1 / (2 : ℝ) ^ 4) :
    ∃ x, eval f x = 0 ∧ eval f (x + e) = 1 ∧ P.run x = 0 ∧ P.run (x + e) = 1 := by
  let bad (x : V n) := P.run x ≠ eval f x
  have small : Fintype.card {x // bad x} * 2 ^ 4 ≤ 2 ^ n := by
    rw [programError, Nat.card_eq_fintype_card,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul] at error
    exact_mod_cast error
  have shifted : Fintype.card {x // bad (x + e)} = Fintype.card {x // bad x} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.addRight e) fun _ => Iff.rfl)
  have union := Fintype.card_subtype_or bad (fun x => bad (x + e))
  rw [shifted] at union
  obtain ⟨x, hx, good⟩ : ∃ x, eval f x = 0 ∧ ¬ (bad x ∨ bad (x + e)) := by
    by_contra! cover
    have le := Fintype.card_subtype_mono (fun x => eval f x = 0)
      (fun x => bad x ∨ bad (x + e)) cover
    have half := balanced flip 0
    rw [Nat.card_eq_fintype_card] at half
    have pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega
  have hy : eval f (x + e) = 1 := by rw [flip, hx, zero_add]
  obtain ⟨left, right⟩ := not_or.mp good
  exact ⟨x, hx, hy, (not_ne_iff.mp left).trans hx, (not_ne_iff.mp right).trans hy⟩

/-- A weak program of size at most a quarter of the cube approximates x₀ + x₁x₂x₃
with error at most one sixteenth. It agrees at both ends of a first-coordinate edge. -/
theorem weak_program_upper_applied :
    ∃ m : ℕ, 2 ≤ m ∧
      let n := m + 4
      ∃ (f : Coeff n 3) (s : ℕ) (P : Program n s),
        (∀ x, eval f x = x 0 + x 1 * (x 2 * x 3)) ∧
        (∃ u : Term n 3, u.val.card = 3 ∧ f u = 1) ∧
        (∀ a : F, Nat.card {x // eval f x = a} * 2 = 2 ^ n) ∧
        eval f 0 = 0 ∧ eval f (Pi.single 0 1) = 1 ∧
        P.IsWeak ∧ programError (eval f) P ≤ 1 / (2 : ℝ) ^ 4 ∧ s * 2 ^ 2 ≤ 2 ^ n ∧
        ∃ x : V n,
          let y := x + Pi.single 0 1
          eval f x = 0 ∧ eval f y = 1 ∧ P.run x = 0 ∧ P.run y = 1 := by
  obtain ⟨C, N, hC, upper⟩ := weak_program_upper 1 4 le_rfl (by decide)
  let m := N + C * 2
  have hm : 2 ≤ m := by unfold m; omega
  have large : N ≤ m + 4 := by unfold m; omega
  have room : C * 2 ^ 1 ≤ m + 4 := by rw [pow_one]; unfold m; omega
  refine ⟨m, hm, ?_⟩
  obtain ⟨f, formula, degree, flip⟩ := cubic_coeffs m
  obtain ⟨s, P, weak, error, size⟩ := upper (m + 4) 2 large (by decide) room f
  refine ⟨f, s, P, formula, degree, balanced flip, ?_, ?_, weak, error, size, ?_⟩
  · simp [formula]
  · simp [formula]
  · exact correct_pair (f := f) (e := Pi.single 0 1) (P := P) flip error

end PolynomialSums.Examples
