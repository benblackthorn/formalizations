module

public import ConductorDescent.Interval.ShapeArrange
import ConductorDescent.Interval.LabelsUnique
import ConductorDescent.Interval.BasisRepeated
import ConductorDescent.Interval.CrossTotals

/-!
# Applying the arithmetic reduction to actual slot labels

If one of the two lists has a duplicate at a larger prime, the
uncompressed lift already works. In all other cases the two tests
on slot incidences give the hypotheses of the reduced check.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q j : ℕ} {G : Type u} [Group G] [Fintype G]
  {W V : G → ℂ} {A : Marked k p (Fin 3) W} {B : Marked k p (Fin 3) V}

private theorem tiny {S T : Slots p (Fin 3) G} {a b : Fin 3 → Label k}
    (n : Fintype.card G = 4 * p - 1) (eq : p = 11) (dv : Slots.Divisible S T a b) :
    ∀ i j u v, ¬ Double a b i j u v := by
  subst p
  exact no_double (by omega : Fintype.card G = 43) dv

private theorem unrestricted {S T : Slots p (Fin 3) G} {a b : Fin 3 → Label k}
    (pp : p.Prime) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (qlo : k.minFac ≤ q)
    (dv : Slots.Divisible S T a b) : Rules q a b := by
  have hi : q ≤ 17 → p ≤ 17 := by omega
  have sm : q = 11 → p = 11 := by omega
  exact ⟨dv.no_isolated pp.two_le (end_coprime n).1,
    fun low => no_chain pp lo (hi low) n dv, fun small => tiny n (sm small) dv⟩

omit [Fintype G] in
theorem reverse_cycles {t : G} (h : SplitsIntoCycles j p (correctedList W V t)) :
    SplitsIntoCycles j p (correctedList V W t) := by
  obtain ⟨c, norm, e, row⟩ := h
  refine ⟨c, norm, e.trans (Equiv.sumComm _ _), fun i z => ?_⟩
  rw [← row]
  simp only [Equiv.trans_apply]
  cases e (i, z) <;> rfl

theorem apply_tests (pp : p.Prime) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G) (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t))
    (active : ∃ i, pair A.code B.code i ≠ 0) (bad : ¬ Spanned p (pair A.code B.code)) :
    ∃ q, Nat.Prime q ∧ 11 ≤ q ∧ q ≤ 31 ∧ Arranged k p q := by
  have test : p ≤ 17 ∨ Distinct A ∧ Distinct B := by
    by_cases hi : p ≤ 17
    · exact Or.inl hi
    have odd := pp.odd_of_ne_two (by omega)
    have large : 19 ≤ k.minFac := by obtain ⟨m, eq⟩ := odd; omega
    refine Or.inr ⟨?_, ?_⟩
    · by_contra d
      exact bad (Basis.repeated large (Marked_preimage A) (Marked_preimage B) d)
    by_contra d
    exact bad (swapped (Basis.repeated large (Marked_preimage B) (Marked_preimage A) d))
  have first := no_lone pp lo n ft test l r cyc
  have second := no_lone pp lo n ft (test.imp_right And.symm) r l
    (fun t ne => reverse_cycles (cyc t ne))
  have pre (i : Place) : ∃ u, p • u = pair A.code B.code i := by
    rcases i with i | i
    · exact Marked_preimage A i
    exact Marked_preimage B i
  have min : 11 ≤ k.minFac := by omega
  obtain ⟨paired, q, qp, lower, upper, hit⟩ :=
    reduction min pre (repeated (by omega) first second) active bad
  have dv := divisible A B pp.pos l r cyc
  refine ⟨q, qp, min.trans lower, upper, arrange (a := A.code) (b := B.code) ?_⟩
  exact ⟨paired, pre, hit, unrestricted pp least lo n lower dv,
    unrestricted pp least lo n lower dv.swap, bad⟩

end ConductorDescent.Interval.Shape
