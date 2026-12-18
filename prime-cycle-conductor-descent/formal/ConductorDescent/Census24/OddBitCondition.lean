module

public import ConductorDescent.Census24.OddOpposite

/-!
# A parity condition on each pair of opposite digits

The odd column has no site projecting to zero. Compare any
digit to the digit of the same label above zero. The two
quadratic terms and the twenty-four marks are even.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

variable {q : ℕ} [NeZero q] {u v : Word q}

theorem pairDigit_reduce (hq : q.Coprime 5) (d : ZMod 5) (x : ZMod q) :
    reduce q (pairDigit hq d x) = d :=
  ((pairDigit_eq hq).mp rfl).1

theorem negative (hq : q.Coprime 5) (d : ZMod 5) (x : ZMod q) :
    -pairDigit hq d x = pairDigit hq (-d) (-x) := by
  rw [pairDigit_eq, map_neg, map_neg, pairDigit_reduce, pairDigit_label]
  exact ⟨rfl,rfl⟩

/-- The odd column on the fibre over a fixed projected digit. -/
@[expose]
def pick (hq : q.Coprime 5) (u : Word q) (d : ZMod 5) (x : ZMod q) :=
  half u (pairDigit hq d x)

/-- Multiplicity of one oriented label in the two opposite fibres. -/
@[expose]
def paired (hq : q.Coprime 5) (u : Word q) (d : ZMod 5) (x : ZMod q) :=
  pick hq u d x + pick hq u (-d) (-x)

theorem equal_bits (hq : q.Coprime 5) (hu : Complete u) (hv : Complete v)
    (hp : Pooled u v) (ha : Profile (reduce q ∘ u)) (hb : Profile (reduce q ∘ v))
    (d : ZMod 5) (x : ZMod q) : paired hq u d x % 2 = paired hq v d x % 2 := by
  have he := norm_pair hu hv hp (pairDigit hq d x) (pairDigit hq 0 x)
    (label_eq.mpr (by rw [pairDigit_label, pairDigit_label]))
  have hm := pairDigit_reduce hq 0 x
  have hn := pairDigit_reduce hq 0 (-x)
  simp only [norm, negative, neg_zero, empty ha hm, empty hb hm, empty ha hn,
    empty hb hn] at he
  unfold paired pick
  omega

end Parity

end ConductorDescent.Census24.OddLabels
