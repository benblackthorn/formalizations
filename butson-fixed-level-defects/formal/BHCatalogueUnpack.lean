module

public import BHCatalogueBounds

/-! Interpret a packed certificate as a family of vectors over the target
field. The second component evaluates at the positive square root of two
over the reals and at zero over the rationals. -/

public section

noncomputable section
namespace BHCatalogue

open Packing

variable {K : Type} [Field K]
variable {real : Bool} {e : Board} {d : ℕ} {b : Blocks} {p : J → Ticket}

private def value (h : K) : Code →+ K where
  toFun x := (x.1 : K) + h * (x.2 : K)
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

private theorem value_term {h : K} (square : h ^ 2 = if real then 2 else 0) (c x : Code) :
    value h (term real c x) = ((c.1 : K) + h * c.2) * value h x := by
  have factor : ((if real then 2 else 0 : ℤ) : K) = h ^ 2 := by
    rw [square]
    split <;> simp
  simp only [value, AddMonoidHom.coe_mk, ZeroHom.coe_mk, term, Int.cast_add, Int.cast_mul,
    factor]
  ring

private def vector (h : K) (b : Blocks) (u : J) : Matrix I I K :=
  Matrix.of fun i j => value h (digit b i j u)

private theorem value_row {h : K} (square : h ^ 2 = if real then 2 else 0)
    (e : Board) (b : Blocks) (i k : I) (t : Fin 4) (u : J) :
    row real h e i k t (vector h b u) = value h (digitRow real e b i k t u) := by
  simp only [digitRow, map_sum, value_term square, map_sub, row, vector, Matrix.of_apply]

private theorem value_single (h : K) {x : Code} {u v : J} {s : ℕ}
    (eq : x = if u = v then ((s : ℤ), 0) else 0) :
    value h x = if u = v then (s : K) else 0 := by
  rw [eq]
  split <;> simp [value]

/-- Every packed check is valid on the first d directions and distinguishes
the designated pivot from all other vectors after field evaluation. -/
theorem Good.pivot [CharZero K] (g : Good real e d b p) {h : K}
    (square : h ^ 2 = if real then 2 else 0) : ∃ B, Pivot real h e d B := by
  refine ⟨vector h b, g.1, ?_, ?_, ?_⟩
  · intro v
    exact ⟨fun i => by rw [vector, Matrix.of_apply, digit_zero (g.2.1 i).1, map_zero],
      fun j => by rw [vector, Matrix.of_apply, digit_zero (g.2.1 j).2, map_zero]⟩
  · intro v lt i k ik t
    have low := g.2.2.1 i k ik t
    rw [← encode_row] at low
    have eq := prefix_zero (fun u => (row_bound real e b i k t u).mono (by decide)) low v lt
    rw [value_row square, eq, map_zero]
  · intro u
    obtain ⟨pos, hi, branch⟩ := g.2.2.2 u
    let q := p u
    let s := q.2.2.2
    refine ⟨(s : K), Nat.cast_ne_zero.mpr (Nat.ne_of_gt pos), ?_⟩
    by_cases lt : u.val < d
    · rw [ite_eq_left lt] at branch ⊢
      rw [← encode_digit] at branch
      refine ⟨q.1, q.2.1, fun v => ?_⟩
      exact value_single h (one_digit
        (fun w => (digit_bound b q.1 q.2.1 w).mono (by decide)) u hi branch v)
    · rw [ite_eq_right lt] at branch ⊢
      obtain ⟨ik, test⟩ := branch
      rw [← encode_row] at test
      refine ⟨q.1, q.2.1, ik, q.2.2.1, fun v => ?_⟩
      rw [value_row square]
      exact value_single h (one_digit (row_bound real e b q.1 q.2.1 q.2.2.1) u hi test v)

/-- Evaluation of the real certificate at the positive square root of two. -/
theorem Good.pivot_real (g : Good true e d b p) : ∃ B, Pivot true (Real.sqrt 2) e d B :=
  g.pivot (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Evaluation of the rational certificate at zero. -/
theorem Good.pivot_rat (g : Good false e d b p) : ∃ B, Pivot false (0 : ℚ) e d B :=
  g.pivot (by simp)

end BHCatalogue
end
