module

public import ConductorDescent.Census24.OddFourier
public import ConductorDescent.Census24.OddSignsMatch

/-!
# Computing the four projected contributions

Read the list of labels at each projected digit in each
direction. No reduction of intermediate products beyond the
power table is needed.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Block

namespace Parity.Parameters

variable (s : Parameters) {q : ℕ}

/-- The exponent for the label multiplier in a chosen direction. -/
@[expose]
def index (q : ℕ) (back : Bool) (x : ℕ) :=
  if back then (if x == 0 then 0 else q-x) else x

/-- An integer representative of one projected contribution. -/
@[expose]
def tone (q : ℕ) (d : ZMod 5) (l : List ℕ) (back : Bool) : ℕ :=
  let angle := if back then -d else d
  (s.z^angle.val % s.p) * (l.map (fun x => s.t^(index q back x) % s.p)).sum

/-- Evaluation of one pair of opposite projected digits. -/
@[expose]
def signal (q : ℕ) (d : ZMod 5) (b : Block) (back : Bool) : ℕ :=
  s.tone q d b.1 back + s.tone q (-d) b.2 back

variable [NeZero q] {hq : q.Coprime 5} {u : Word q} {d : ZMod 5} {l : List ℕ}

/-- The part of the odd-column evaluation supported over d. -/
def sectionSum (hq : q.Coprime 5) (u : Word q) (back : Bool) (d : ZMod 5) :=
  ∑ x : ZMod q, (pick hq u d x : ZMod s.p) *
    s.chi (if back then -pairDigit hq d x else pairDigit hq d x)

theorem tone_value (back : Bool) (h : Realizes hq u d l) :
    (s.tone q d l back : ZMod s.p) = s.sectionSum hq u back d := by
  simp only [tone, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_list_sum, List.map_map]
  rw [h.sum, sectionSum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  cases back <;> simp only [Bool.false_eq_true, ite_false, ite_true, negative, read,
    Function.comp_apply, ZMod.natCast_mod, Nat.cast_pow, index, beq_iff_eq, ZMod.val_eq_zero,
    ZMod.neg_val, nsmul_eq_mul, mul_left_comm]

private theorem total (hq : q.Coprime 5) (u : Word q) (back : Bool) :
    s.line u back = ∑ d, s.sectionSum hq u back d := by
  let e := (ZMod.chineseRemainder hq.symm).symm.toEquiv
  rw [line, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

theorem line_value {m n : Block} (hp : Profile (reduce q ∘ u))
    (hm : Describes hq u 1 m) (hn : Describes hq u 2 n) (back : Bool) :
    (↑(s.signal q 1 m back + s.signal q 2 n back) : ZMod s.p) = s.line u back := by
  have he : (univ : Finset (ZMod 5)) = {0,1,-1,2,-2} := by decide
  have hz : s.sectionSum hq u back 0 = 0 := by
    unfold sectionSum pick
    refine sum_eq_zero fun i _ => ?_
    rw [empty hp (pairDigit_reduce hq 0 i), Nat.cast_zero, zero_mul]
  rw [s.total hq, he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_pair (by decide), hz, zero_add]
  simp only [signal, Nat.cast_add, tone_value _ _ hm.1, tone_value _ _ hm.2,
    tone_value _ _ hn.1, tone_value _ _ hn.2, add_assoc]

end Parity.Parameters

end ConductorDescent.Census24.OddLabels
