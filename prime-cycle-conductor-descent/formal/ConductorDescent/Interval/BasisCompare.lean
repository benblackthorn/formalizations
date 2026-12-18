module

public import ConductorDescent.Interval.BasisGenerate

/-!
# Reading a system in six or fewer coordinates

Integer coordinate forms reinstate repeated and signed labels.
Comparisons are formed before lifting, so every new equality required
after lifting is already among the chosen equations.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {I : Type} [Fintype I] {E : Type} [AddCommGroup E] {k p : ℕ}

theorem eval_gap (a : Fin 3 → Row I) (x : I → E) (i j : Option (Fin 3)) :
    eval (gap a i j) x = gap (fun t => eval (a t) x) i j := by
  rw [gap, gap, eval_sub]
  cases i <;> cases j <;> simp [eval_zero]

theorem eval_edge (a : Place → Row I) (x : I → E) (s : Edge) :
    eval (edge a s) x = edge (fun t => eval (a t) x) s := by
  cases s <;> exact eval_gap _ _ _ _

/-- The system consists of comparisons that hold on the original labels. -/
@[expose]
def Comparison (a : Place → Row I) (x : I → E) (r : Row I) : Prop :=
  (∃ s t, r = edge a s - edge a t) ∧ eval r x = 0

theorem span {a : Place → Row I} {x : I → Label k} {f : Place → Label k}
    (eq : ∀ t, eval (a t) x = f t) (h : Generated p (Comparison a x) x) :
    Spanned p f := by
  obtain ⟨J, _, v, c, ok, cols⟩ := h
  refine ⟨J, inferInstance, fun j t => eval (a t) (v j), c, fun j s t d => ?_, fun t => ?_⟩
  · have test : Comparison a x (edge a s - edge a t) := by
      refine ⟨⟨s, t, rfl⟩, ?_⟩
      rw [eval_sub, eval_edge, eval_edge, funext eq, d, sub_self]
    have e := ok j _ test
    rwa [eval_sub, eval_edge, eval_edge, sub_eq_zero] at e
  rw [← eval_columns, ← eq]
  unfold eval
  rw [smul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_comm, cols]

theorem Marked_preimage {G : Type u} {W : G → ℂ} (A : Marked k p (Fin 3) W)
    (i : Fin 3) : ∃ y, p • y = A.code i := by
  refine ⟨read A.hk (A.letters (some i)), value_injective ?_⟩
  exact (Units.val_pow_eq_pow_val _ _).trans (A.at_slot (some i)).symm

end ConductorDescent.Interval.Basis
