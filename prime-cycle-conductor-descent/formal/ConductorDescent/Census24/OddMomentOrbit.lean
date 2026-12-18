module

public import ConductorDescent.Census24.OddMomentTime
public import ConductorDescent.Applications.CensusVariants
import Mathlib.Algebra.Field.ZMod

/-!
# Transporting the label obstruction

Adjunction reverses time and negates both the projected digit and the label.
Common scaling of the projected digits reindexes the equations.
Thus it suffices to check one representative of each class.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ} {w : Census.Word} {a : Assignment q} {p r : Census.Words}

private def reverseLabels (a : Assignment q) : Assignment q := fun i => -a (-i)

private theorem Marked.flip (h : Marked (Census.adjoint w) a) :
    Marked w (reverseLabels a) := by
  have he (d : ZMod 5) : subtotal w (reverseLabels a) d =
      -subtotal (Census.adjoint w) a (-d) := by
    rw [subtotal, subtotal, ← Equiv.sum_comp (Equiv.neg (ZMod 24))
      (fun i => if Census.adjoint w i = -d then a i else 0)]
    simp only [Census.adjoint, reverseLabels, Equiv.neg_apply, neg_neg, neg_inj,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  refine ⟨fun d e => by rw [he, he, h.flat],fun d hd => ?_⟩
  obtain ⟨i,hi,ha⟩ := h.mark _ (neg_ne_zero.mpr hd)
  exact ⟨-i,neg_inj.mp hi,by simp only [reverseLabels, neg_neg, ha, neg_zero]⟩

private theorem reversed (w : Census.Word) (a : Assignment q) (t : ZMod 24) (d : ZMod 5) :
    moment w (reverseLabels a) t d = moment (Census.adjoint w) a t d := by
  let e := (Equiv.addRight t).trans (Equiv.neg (ZMod 24))
  rw [moment, moment, ← Equiv.sum_comp e
    (fun i => if Census.adjoint w (i+t) - Census.adjoint w i = d then a (i+t) - a i else 0)]
  have he (i : ZMod 24) : e i + t = -i := by
    change -(i+t) + t = -i
    rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  have hf (i : ZMod 24) : e i = -(i+t) := rfl
  simp only [he]
  simp only [Census.adjoint, reverseLabels, hf, neg_neg, neg_sub_neg]

theorem Exact.first (h : Exact q p) : Exact q (Census.adjoint p.1, p.2) := by
  intro a b hab
  have hj : Fits p (reverseLabels a) b := by
    refine ⟨hab.left.flip, hab.right, fun t d => ?_⟩
    rw [reversed]
    exact hab.pooled _ _
  obtain ⟨ha,hb⟩ := h _ _ hj
  refine ⟨?_,hb⟩
  funext i
  simpa only [reverseLabels, Pi.zero_apply, neg_neg, neg_eq_zero] using congrFun ha (-i)

theorem Exact.swap (h : Exact q p) : Exact q p.swap := by
  intro a b hab
  apply And.symm
  exact h _ _ ⟨hab.right,hab.left,fun t d => by rw [add_comm]; exact hab.pooled _ _⟩

private theorem coefficient {k : ZMod 5} (hk : k ≠ 0)
    (h : Marked (fun i => k*w i) a) : Marked w a := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨fun d e => ?_,fun d hd => ?_⟩
  · simpa only [subtotal, mul_right_inj' hk] using h.flat (k*d) (k*e)
  obtain ⟨i,hi,ha⟩ := h.mark _ (mul_ne_zero hk hd)
  exact ⟨i,mul_left_cancel₀ hk hi,ha⟩

theorem Exact.scale (h : Exact q p) {k : ZMod 5} (hk : k ≠ 0) :
    Exact q (Census.scale k p) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro a b hab
  refine h a b ⟨coefficient hk hab.left,coefficient hk hab.right,fun t d => ?_⟩
  simpa only [Census.scale, moment, ← mul_sub, mul_right_inj' hk] using hab.pooled t (k*d)

theorem Exact.reaches (h : Exact q p) (e : Census.Reaches p r) : Exact q r := by
  induction e with
  | start => exact h
  | translate _ u v ih => exact ih.translate u v
  | dilate _ hm ih => exact ih.dilate hm
  | scale _ hk ih => exact ih.scale hk
  | first _ ih => exact ih.first
  | second _ ih => exact ih.swap.first.swap
  | swap _ ih => exact ih.swap

end ConductorDescent.Census24.OddLabels
