module

public import ConductorDescent.Interval.Peak.Obstruction
public import ConductorDescent.Interval.Peak.SmallOrder
public import ConductorDescent.Interval.Peak.Cap

/-!
# Obstruction to divisibility for two full-slot transitions
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

/-- Two transitions between full slots cannot have pooled counts
divisible by p at every lag. No disjointness or commutativity assumed. -/
theorem no_full_counts (hp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (X Y : Side p G) (dv : ∀ t, p ∣ X.entry Y t) : False := by
  obtain ⟨k,h⟩ := setup lo n dv
  have lb : 43 ≤ Fintype.card G := by omega
  have odd : Odd (Fintype.card G) := Nat.odd_iff.mpr (by omega)
  have : IsCyclic G := cyclic hp lo n (h.card_le lb odd)
  let : CommGroup G := IsCyclic.commGroup
  exact Harmonic.impossible h lb odd

end Full

end ConductorDescent.Interval.Peak
