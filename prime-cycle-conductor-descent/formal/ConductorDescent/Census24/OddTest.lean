module

public import ConductorDescent.Census24.OddTones
public import ConductorDescent.Census24.OddPairCover

/-!
# The parity comparison

The first meeting supplies the projected digits one and four,
the second supplies two and three. A true lift must pass the
single modulus test on this ordered pair of meetings.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset
open Packed renaming Group → Block

namespace Parity

instance (s : Parameters) (q : ℕ) : Decidable (s.Good q) := by
  unfold Parameters.Good
  infer_instance

/-- The forward and reverse evaluations of a block. -/
@[expose]
def entry (q : ℕ) (s : Parameters) (d : ZMod 5) (b : Block) : ℕ × ℕ :=
  (s.signal q d b false,s.signal q d b true)

/-- The product of the two evaluations with the mark. -/
@[expose]
def amount (x y : ℕ × ℕ) : ℕ :=
  (1+2*(x.1+y.1)) * (1+2*(x.2+y.2))

/-- A necessary comparison on two successive meetings. -/
@[expose]
def passes (q : ℕ) (s : Parameters) (m n : Meeting) : Bool :=
  ((amount (entry q s 1 m.1) (entry q s 2 n.1) +
    amount (entry q s 1 m.2) (entry q s 2 n.2)) % s.p) == 50

variable {q : ℕ} [Fact q.Prime] {hq : q.Coprime 5} {s : Parameters}
  {u v : Word q} {m n : Meeting}

private theorem amount_eq {x y : Block} (s : Parameters)
    (hp : Profile (reduce q ∘ u)) (hx : Describes hq u 1 x) (hy : Describes hq u 2 y) :
    (↑(amount (entry q s 1 x) (entry q s 2 y)) : ZMod s.p) = s.square u := by
  rw [amount, Nat.cast_mul]
  simp only [entry, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  have he (back : Bool) := s.line_value hp hx hy back
  simp only [Nat.cast_add] at he
  rw [he, he, Parameters.square]

theorem pass (hs : s.Good q) (hu : Complete u) (hv : Complete v) (hp : Pooled u v)
    (ha : Profile (reduce q ∘ u)) (hb : Profile (reduce q ∘ v))
    (hm : Occurs hq u v 1 m) (hn : Occurs hq u v 2 n) : passes q s m n = true := by
  have ht := Parameters.fifty hq hs hu hv hp
  rw [← amount_eq s ha hm.1 hn.1, ← amount_eq s hb hm.2 hn.2,
    ← Nat.cast_add, ← Nat.cast_ofNat (n := 50)] at ht
  have : NeZero s.p := ⟨(Nat.zero_lt_of_lt hs.1).ne'⟩
  have he := congrArg ZMod.val ht
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hs.1] at he
  exact beq_iff_eq.mpr he

end Parity

end ConductorDescent.Census24.OddLabels
