module

public import BHSecantCountsStatement
public import BHT10InversionStatement

/-! The exceptional permutation interchanges zero and one. -/

public section

namespace Butson.Transposition

open Equiv Secant BHT10Inversion

/-- The return cycles and slope indices at each centre for the transposition. -/
@[expose] def LocalCounts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let π : Perm (ZMod p) := swap 0 1
    (∀ c, c = 0 ∨ c = 1 → b π c = 3 ∧ m π c = 1) ∧
    (∀ c, c ≠ 0 → c ≠ 1 →
      let τ := swap (2 * c) (2 * c - 1)
      rho π c = τ * π ∧
      (2 * c = 1 → τ = π ∧ b π c = p) ∧
      (2 * c ≠ 1 → Perm.Disjoint τ π ∧ b π c = p - 2) ∧
      ∃ t : (ZMod p)ˣ, (t : ZMod p) = (c - 1) / c ∧
        D π c = {1, t, t⁻¹} ∧ ratioGroup π c = Subgroup.zpowers t ∧
        m π c * orderOf t = p - 1)

/-- Both sums over centres and the resulting expressions after subtracting the phases. -/
@[expose] def Totals : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let π : Perm (ZMod p) := swap 0 1
    (∑ c, b π c) = p ^ 2 - 4 * p + 12 ∧
    (∑ c, m π c) = gamma (p - 1) - p + 3 ∧
    realCount π - (2 * p ^ 2 - 1) = (p - 1) * (p ^ 2 - 4 * p + 11) ∧
    rationalCount π - (2 * p ^ 2 - 1) = (p - 1) * (gamma (p - 1) + 2)

end Butson.Transposition
