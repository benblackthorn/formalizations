module

public import ConductorDescent.Census24.OddLabelSum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-!
# A second condition on opposite digits

Weight the parity equation by the label. The quadratic terms
reduce to first moments, and the resulting factor of five can
be cancelled in every remaining field.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

variable {q : ℕ} [NeZero q] {u v : Word q}

private theorem reverse_sum (hq : q.Coprime 5) (u : Word q) (d : ZMod 5) :
    (∑ x : ZMod q, (half u (-pairDigit hq d x) : ZMod q) * x) = -weight (half u) (-d) := by
  rw [← Equiv.sum_comp (Equiv.neg (ZMod q)), weight_sum hq, ← sum_neg_distrib]
  simp only [Equiv.neg_apply, negative, neg_neg, mul_neg]

private theorem norm_weight (hq : q.Coprime 5) (hu : Profile (reduce q ∘ u)) (d : ZMod 5) :
    weight (norm u) d = 5*(weight (half u) (-d) - weight (half u) d) := by
  rw [weight_sum hq]
  simp only [norm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]
  rw [reverse_sum hq, ← weight_sum hq (half u), ← weight_sum hq (overlap u),
    overlap_weight hu]
  ring

private theorem weighted (hq : q.Coprime 5) (hu : Complete u) (hv : Complete v)
    (hp : Pooled u v) (d : ZMod 5) :
    weight (norm u) d + weight (norm v) d =
      weight (norm u) 0 + weight (norm v) 0 := by
  have hm (e : ZMod 5) (x : ZMod q) :
      (↑(mark (pairDigit hq e x)) : ZMod q) * x = 0 := by
    by_cases hx : x = 0
    · rw [hx, mul_zero]
    have hn : pairDigit hq e x ≠ 0 :=
      fun h => hx (by rw [← pairDigit_label hq e x, h, map_zero])
    rw [show mark (pairDigit hq e x) = 0 from ite_eq_right hn, Nat.cast_zero, zero_mul]
  simp only [weight_sum hq, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he := norm_pair hu hv hp (pairDigit hq d x) (pairDigit hq 0 x)
    (label_eq.mpr (by rw [pairDigit_label, pairDigit_label]))
  have hh := congrArg (fun n : ℕ => (n : ZMod q) * x) he
  simpa only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, hm, mul_zero, add_zero] using hh

/-- The oriented sum of one block. -/
@[expose]
def difference (hq : q.Coprime 5) (u : Word q) (d : ZMod 5) : ZMod q :=
  (∑ x, (pick hq u d x : ZMod q)*x) - ∑ x, (pick hq u (-d) x : ZMod q)*x

variable [Fact q.Prime]

theorem opposite_sum (hq : q.Coprime 5) (hu : Complete u) (hv : Complete v)
    (hp : Pooled u v) (ha : Profile (reduce q ∘ u)) (hb : Profile (reduce q ∘ v))
    (d : ZMod 5) : difference hq u d = -difference hq v d := by
  have hh := weighted hq hu hv hp (-d)
  rw [norm_weight hq ha, norm_weight hq hb, norm_weight hq ha, norm_weight hq hb,
    neg_zero, neg_neg, sub_self, sub_self, mul_zero, zero_add, ← mul_add] at hh
  have hn : (5 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 5)]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mp hq
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [eq_neg_iff_add_eq_zero]
  simpa only [difference, pick, weight_sum hq] using (mul_eq_zero.mp hh).resolve_left hn

end Parity

end ConductorDescent.Census24.OddLabels
