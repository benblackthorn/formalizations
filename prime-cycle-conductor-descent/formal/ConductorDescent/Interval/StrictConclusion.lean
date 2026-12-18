module

public import ConductorDescent.Interval.AssemblyBuild
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.Seven

/-!
# From adjusted rows to literal descent

The nonvanishing theorem gives the two signs. Once both
are negative and the partitions are uniform, the earlier
one-, two- and three-cycle arguments finish the descent.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset
open scoped Classical

variable {k : ℕ} {G : Type u} [Group G] [Fintype G]

/-- The signed conclusion needed below the four-cycle endpoint. -/
@[expose]
def Ready (k : ℕ) (A B : G → ℂ) : Prop :=
  rowSum A = -1 ∧ rowSum B = -1 ∧
    ∃ r h : ℕ, r.Prime ∧ r ∣ k ∧ h ≤ 3 ∧ Assembly.Parts h r (A, B)

theorem conclude (ko : Odd k) (least : 7 = k.minFac) (hi : Fintype.card G ≤ 26)
    (ft : FeitThompson G)
    (ready : ∀ A B, (A, B) ∈ legendrePairs k G →
      (rowSum A = -1 ∨ rowSum A = 1) → (rowSum B = -1 ∨ rowSum B = 1) → Ready k A B)
    (some : (legendrePairs k G).Nonempty) : Assembly.Result k 7 G := by
  apply Assembly.build ko least (by omega) _ _ some
  · intro P pair
    obtain ⟨a, ha, b, hb, norm, sa, sb⟩ := signed_pair ko pair
      (SmallNorm.seven ko least (by omega) pair)
      (SmallNorm.seven ko least (by omega) (swap_pair pair))
    obtain ⟨neg, neg', _⟩ := ready _ _ norm sa sb
    exact ⟨a, ha, b, hb, norm, neg, neg'⟩
  intro P pair
  obtain ⟨_, _, r, h, rp, rd, small, parts⟩ := ready _ _ pair.1 (.inl pair.2.1) (.inl pair.2.2)
  have hit := parts.short ko least.le rp rd ft pair small
  exact ⟨r, h, rp, rd, parts, ⟨P, hit.1⟩, fun _ => hit⟩

end ConductorDescent.Interval.Strict
