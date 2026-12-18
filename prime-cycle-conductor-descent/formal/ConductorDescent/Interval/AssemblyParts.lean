module

public import ConductorDescent.Statements.PhaseFibre
import ConductorDescent.Interval.AssemblyTwo
import ConductorDescent.Interval.LabelsThree
import ConductorDescent.Interval.LabelsMass
import ConductorDescent.Interval.Normalization

/-!
# Literal descent for a uniform partition with at most three cycles

In one cycle the marked slot contains every site. Two cycles reduce
to the earlier boundary argument and three to the difference-colouring
test. The length follows directly from the occurrence equivalence.
-/

public section

namespace ConductorDescent.Interval.Assembly

universe u v

open Boundary Finset
open scoped Classical

variable {k r h : ℕ} {G : Type u} [Group G] [Fintype G] {P : (G → ℂ) × (G → ℂ)}

/-- A common cycle length in the two completed rows and every corrected list. -/
@[expose]
def Parts (h r : ℕ) (P : (G → ℂ) × (G → ℂ)) : Prop :=
  SplitsIntoCycles h r (completedRow P.1) ∧ SplitsIntoCycles h r (completedRow P.2) ∧
    ∀ t : G, t ≠ 1 → SplitsIntoCycles (2 * h) r (correctedList P.1 P.2 t)

omit [Fintype G] [Group G] in
private theorem one {W : G → ℂ} (ko : Odd k) (rp : r.Prime) (row : IsRow k W)
    (split : SplitsIntoCycles 1 r (completedRow W)) : IsRow r W := by
  obtain ⟨A⟩ := Labels.mark (j := 0) ko.pos.ne' rp.ne_zero row split
  exact A.over_prime (fun i => Fin.elim0 i)

theorem Parts.length (parts : Parts h r P) (rp : r.Prime) :
    Fintype.card G + 1 = h * r := by
  obtain ⟨_, _, e, _⟩ := parts.1
  let : Fintype ↥(roots r) := (Set.finite_of_encard_eq_coe (encard_roots rp.pos)).fintype
  have eq := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Labels.phase_card rp.pos] at eq
  exact eq.symm

theorem Parts.short (parts : Parts h r P) (ko : Odd k) (least : 7 ≤ k.minFac)
    (rp : r.Prime) (rd : r ∣ k) (ft : FeitThompson G) (pair : P ∈ normalizedPairs k G)
    (hi : h ≤ 3) : P ∈ normalizedPairs r G := by
  have n := parts.length rp
  rcases show h = 1 ∨ h = 2 ∨ h = 3 by
    have nz : h ≠ 0 := by rintro rfl; rw [zero_mul] at n; omega
    omega with rfl | rfl | rfl
  · exact ⟨⟨one ko rp pair.1.1 parts.1, one ko rp pair.1.2.1 parts.2.1, pair.1.2.2⟩, pair.2⟩
  · exact two_descent ko rp rd (by omega) ft pair parts.1 parts.2.1 parts.2.2
  obtain ⟨l, s⟩ := Labels.three_descent ko.pos.ne' least rp rd
    (by omega : Fintype.card G = 3 * r - 1) pair.1.1 pair.1.2.1 parts.1 parts.2.1 parts.2.2
  exact ⟨⟨l, s, pair.1.2.2⟩, pair.2⟩

end ConductorDescent.Interval.Assembly
