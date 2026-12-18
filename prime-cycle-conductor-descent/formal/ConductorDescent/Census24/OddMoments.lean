module

public import ConductorDescent.Census24.OddProjection
import Mathlib.Algebra.Field.ZMod

/-!
# First moments of a putative lift

Within each row the sums of the labels agree across the five
projected digits. At each lag the pooled sums of the label
differences vanish separately at every projected difference.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- A label at every physical site. -/
abbrev Assignment (q : ℕ) := ZMod 24 → ZMod q

variable {q : ℕ}

/-- Sum of the labels carried by one projected digit. -/
@[expose]
def subtotal (w : Census.Word) (a : Assignment q) (d : ZMod 5) :=
  ∑ i, if w i = d then a i else 0

/-- Sum of the label differences carried by one projected difference. -/
@[expose]
def moment (w : Census.Word) (a : Assignment q) (t : ZMod 24) (d : ZMod 5) :=
  ∑ i, if w (i+t) - w i = d then a (i+t) - a i else 0

/-- The linear constraints on the labels in one row, with the mark. -/
structure Marked (w : Census.Word) (a : Assignment q) : Prop where
  flat : ∀ d e, subtotal w a d = subtotal w a e
  mark : ∀ d, d ≠ 0 → ∃ i, w i = d ∧ a i = 0

/-- The two row conditions and the linear constraints at all lags. -/
structure Fits (p : Census.Words) (a b : Assignment q) : Prop where
  left : Marked p.1 a
  right : Marked p.2 b
  pooled : ∀ t d, moment p.1 a t d + moment p.2 b t d = 0

/-- Every solution of these constraints is trivial. -/
@[expose]
def Exact (q : ℕ) (p : Census.Words) : Prop :=
  ∀ a b : Assignment q, Fits p a b → a = 0 ∧ b = 0

variable [NeZero q] {u v : Word q}

private theorem subtotal_sum (hq : q.Coprime 5) (u : Word q) (d : ZMod 5) :
    subtotal (reduce q ∘ u) (label q ∘ u) d =
      ∑ x, fixed u (pairDigit hq d x) • x := by
  simpa only [subtotal, Function.comp_apply, ite_self, add_zero] using
    projected_sum hq u (fun x => x) d

theorem marked_word (hq : q.Coprime 5) (hu : Complete u) :
    Marked (reduce q ∘ u) (label q ∘ u) := by
  refine ⟨fun d e => ?_,fun _ hd => mark_present hq hu hd⟩
  obtain ⟨xs,hs⟩ := listed hu
  simp only [subtotal_sum hq, inventory_at hq hu hs]

private theorem moment_sum (hq : q.Coprime 5) (u : Word q) (t : ZMod 24) (d : ZMod 5) :
    moment (reduce q ∘ u) (label q ∘ u) t d =
      ∑ x, fixed (differences u t) (pairDigit hq d x) • x := by
  rw [← subtotal_sum hq, moment, subtotal, ← Equiv.sum_comp (Equiv.addRight t)
    (fun i => if (reduce q ∘ differences u t) i = d then
      (label q ∘ differences u t) i else 0)]
  simp only [Function.comp_apply, differences, Equiv.coe_addRight, add_sub_cancel_right, map_sub]

omit [NeZero q] in
private theorem moment_total (t : ZMod 24) (w : Census.Word) (a : Assignment q) :
    ∑ d, moment w a t d = 0 := by
  rw [show (∑ d, moment w a t d) = _ from sum_comm]
  simp only [Fintype.sum_ite_eq, sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight t) a)

variable [Fact q.Prime]

theorem fits_words (hq : q.Coprime 5) (hu : Complete u) (hv : Complete v) (h : Pooled u v) :
    Fits (reduce q ∘ u, reduce q ∘ v) (label q ∘ u) (label q ∘ v) := by
  refine ⟨marked_word hq hu,marked_word hq hv,fun t d => ?_⟩
  by_cases ht : t = 0
  · simp [ht, moment]
  let f := fun e => moment (reduce q ∘ u) (label q ∘ u) t e +
    moment (reduce q ∘ v) (label q ∘ v) t e
  have he (e : ZMod 5) : f e = f d := by
    simp only [f, moment_sum hq, ← sum_add_distrib, ← add_smul]
    refine sum_congr rfl fun x _ => ?_
    rw [pooled_iff.mp h t ht (pairDigit hq e x) (pairDigit hq d x)
      (label_eq.mpr (by rw [pairDigit_label, pairDigit_label]))]
  have hm : ∑ e, f e = 0 := by
    simp only [f, sum_add_distrib, moment_total, add_zero]
  rw [sum_congr rfl (fun i _ => he i), sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hm
  have hn : (↑(5 : ℕ) : ZMod q) ≠ 0 :=
    fun h => (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mp hq
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact (mul_eq_zero.mp hm).resolve_left hn

end ConductorDescent.Census24.OddLabels
