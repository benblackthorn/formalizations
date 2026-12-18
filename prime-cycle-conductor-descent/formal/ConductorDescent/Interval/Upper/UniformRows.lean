module

public import ConductorDescent.Interval.Upper.Bounds
import ConductorDescent.Interval.AssemblyLarge

/-!
# What remains after the signs and lengths are known

Two negative lists use one common prime because their common size
is smaller than the product of any two distinct candidates. Away
from the endpoint three blocks per row suffice for literal descent.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

/-- Uniform negative splittings, before realizing the occurrences. -/
@[expose]
def Agreed (k : ℕ) (A B : G → ℂ) : Prop :=
  ∃ r, Nat.Prime r ∧ r ∣ k ∧ Minus k r A ∧ Minus k r B

/-- Sign and block conclusion for every signed pair. -/
@[expose]
def Signed (k : ℕ) (G : Type u) [Group G] [Fintype G] : Prop :=
  ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
    (rowSum A = -1 ∨ rowSum A = 1) → (rowSum B = -1 ∨ rowSum B = 1) → Agreed k A B

theorem agree (b : Bounds k p G)
    (rp : r.Prime) (rd : r ∣ k) (minus : Minus k r A)
    (qp : q.Prime) (qd : q ∣ k) (other : Minus k q B) : Agreed k A B := by
  have short := b.short
  have eq := single_divisor (n := Fintype.card G + 1) b.least (by omega) (by omega)
    rp rd minus.length qp qd other.length
  subst q
  exact ⟨r, rp, rd, minus, other⟩

theorem agree_positive (b : Bounds k p G)
    (rp : r.Prime) (rd : r ∣ k) (plus : Plus k r A)
    (qp : q.Prime) (qd : q ∣ k) (other : Plus k q B) : q = r := by
  have short := b.short
  have size := b.size
  exact single_divisor (n := Fintype.card G - 1) b.least (by omega) (by omega)
    rp rd plus.length qp qd other.length

variable [Group G]

theorem lists_of (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G) :
    Lists k p A B := ⟨b.odd, b.least, b.lo, b.short, pair.1, pair.2.1, b.lists pair⟩

theorem normalize (b : Bounds k p G) (signed : Signed k G) : Normalizes k G := by
  rintro ⟨U, V⟩ pair
  obtain ⟨a, ha, c, hc, ph, l, t⟩ := signed_inputs b.hk b.least b.lo pair
  obtain ⟨_, _, _, left, right⟩ := signed _ _ ph l t
  exact ⟨a, ha, c, hc, ph, left.1, right.1⟩

theorem conclusion (b : Bounds k p G) (ft : FeitThompson G) (signed : Signed k G) :
    (legendrePairs k G).Nonempty → Result k p G := by
  have hi := b.hi
  have lo := b.lo
  refine Assembly.large b.hk b.odd b.least lo (by omega) ft (normalize b signed) ?_
  rintro strict ⟨U, V⟩ pair
  obtain ⟨r, rp, rd, minus, other⟩ := signed U V pair.1 (.inl pair.2.1) (.inl pair.2.2)
  obtain ⟨h, len⟩ := minus.length
  rw [mul_comm] at len
  have low := b.low rp rd
  have few : h ≤ 3 := by
    by_contra! bad
    have := Nat.mul_le_mul bad low
    omega
  have edge : pairs h ≤ 6 := pairs_mono few
  have lags := negative_lists (lists_of b pair.1) rp rd minus other len (by omega)
  refine ⟨r, h, rp, rd, few, realize b.hk.ne_zero rp minus.2 ?_,
    realize b.hk.ne_zero rp other.2 ?_, fun t ne => realize b.hk.ne_zero rp (lags t ne) ?_⟩
  · rwa [Fintype.card_option]
  · rwa [Fintype.card_option]
  rw [Fintype.card_sum, Fintype.card_option, ← two_mul, mul_assoc, len]

end ConductorDescent.Interval.Upper
