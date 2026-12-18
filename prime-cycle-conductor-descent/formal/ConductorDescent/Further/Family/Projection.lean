module

public import ConductorDescent.Further.Family.Change
import ConductorDescent.Interval.Primary
import ConductorDescent.Interval.Test

/-!
# Projecting each partition

The power map commutes with completion and the two corrected entries.
The projected pair therefore has the same cycle counts.
-/

public section

namespace ConductorDescent.Further.Family

open Boundary

universe u

variable {G : Type u} {h k r L : ℕ} [Group G]

theorem project (pos : 0 < k) (rp : r.Prime) (dvd : r ∣ k) {P : OrderedRows G}
    (rows : IsRow k P.1 ∧ IsRow k P.2) (sp : Partitions h r P) :
    let d := r ^ k.factorization r
    let π := primaryProjection k r
    (IsRow d (π ∘ P.1) ∧ IsRow d (π ∘ P.2)) ∧
      Partitions h r (π ∘ P.1, π ∘ P.2) := by
  intro d π
  obtain ⟨_, _, _, _, maps, _, _, _, _, _, preserve⟩ :=
    projection_preserves_cycles.{u} k r pos rp dvd
  have one : π 1 = 1 := one_pow _
  have row {A : G → ℂ} (a : IsRow k A) (s : SplitsIntoCycles h r (completedRow A)) :
      SplitsIntoCycles h r (completedRow (π ∘ A)) := by
    have eq : completedRow (π ∘ A) = π ∘ completedRow A := by
      funext i
      cases i with
      | none => exact one.symm
      | some _ => rfl
    have complete : IsRow k (completedRow A) := by
      rintro (_|x)
      · exact one_pow k
      · exact a x
    rw [eq]
    exact preserve _ _ _ complete s
  refine ⟨⟨fun x => maps _ (rows.1 x), fun x => maps _ (rows.2 x)⟩,
    row rows.1 sp.1, row rows.2 sp.2.1, fun t ht => ?_⟩
  have lag (a b : ℂ) : π (a * star b) = π a * star (π b) := by
    simp only [π, primaryProjection, mul_pow, star_pow]
  have eq : correctedList (π ∘ P.1) (π ∘ P.2) t = π ∘ correctedList P.1 P.2 t := by
    funext i
    rcases i with (_|x)|(_|x)
    · exact one.symm
    · exact (lag _ _).symm
    · exact one.symm
    · exact (lag _ _).symm
  change SplitsIntoCycles (2 * h) r (correctedList (π ∘ P.1) (π ∘ P.2) t)
  rw [eq]
  exact preserve _ _ _ (Interval.corrected_row (P := P) rows.1 rows.2 t) (sp.2.2 t ht)

end ConductorDescent.Further.Family
