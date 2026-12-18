module

public import ConductorDescent.SmallNorm.SevenRows
public import ConductorDescent.SmallNorm.PuncturedCycles
public import ConductorDescent.Interval.Threshold
import ConductorDescent.Interval.Splitting
import ConductorDescent.Boundary.Splitting

/-!
# Completing a companion row by seventh roots

The completed list either contains a whole base seven-cycle, or each
added occurrence requires its own punctured cycle. In the first case
we split the physical remainder directly. In the second case we assign
the added occurrences to the cycles of the completed list.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k p gap : ℕ} {X : Multiset ℂ} {S : Finset (Fin 7)}

theorem seventh_complete (S : Finset (Fin 7)) :
    seventhBag Sᶜ + seventhBag S = cycleBag 7 1 := by
  have union : S.val + Sᶜ.val = univ.val := by
    have eq : S.disjUnion Sᶜ disjoint_compl_right = univ :=
      (disjUnion_eq_union S Sᶜ disjoint_compl_right).trans (union_compl S)
    exact congrArg Finset.val eq
  rw [add_comm, seventhBag, seventhBag, ← Multiset.map_add, union]
  simp [cycleBag, rowBag]

private theorem distinct (S : Finset (Fin 7)) : (seventhBag S).Nodup := by
  apply Multiset.Nodup.map _ S.nodup
  intro i j eq
  exact Fin.ext ((root_primitive 7 (by decide)).pow_inj i.isLt j.isLt eq)

/-- With room for at most one longer marked cycle, the companion consists of
the selected seventh roots, or of punctured cycles at the omitted letters,
together with any remaining whole cycles. -/
theorem marked_row (hk : 0 < k) (sd : 7 ∣ k) (pp : p.Prime) (least : p = k.minFac)
    (jump : ∀ q : ℕ, q.Prime → q ∣ k → q ≠ 7 → q ≠ p → p + gap ≤ q)
    (letters : AllLetters k X) (sum : X.sum = (seventhBag S).sum)
    (bound : Interval.BelowThreshold k ((seventhBag Sᶜ).card + X.card))
    (size : X.card < (p - 1) * (seventhBag Sᶜ).card + 2 * gap) :
    (∃ Y, Cycles k Y ∧ X = seventhBag S + Y) ∨
    (∃ Y, Cycles k Y ∧ X = punctures p (seventhBag Sᶜ) + Y) ∨
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ p + gap ≤ q ∧ ∃ z R, seventhBag Sᶜ = z ::ₘ R ∧
      ∃ Y, Cycles k Y ∧ X = puncture q z + (punctures p R + Y) := by
  by_cases enough : seventhBag S ≤ X
  · obtain ⟨Y, eq⟩ := exists_add_of_le enough
    have sub : Y ≤ X := by rw [eq]; exact le_add_self
    have ly : AllLetters k Y := fun z h => letters _ (Multiset.mem_of_le sub h)
    have small := bound.restrict (dvd_refl _) ((Multiset.card_le_card sub).trans
      (Nat.le_add_left _ _))
    rw [eq, Multiset.sum_add] at sum
    exact .inl ⟨Y, Interval.cycles_below_threshold hk ly small (add_eq_left.mp sum), eq⟩
  have miss : ¬cycleBag 7 1 ≤ seventhBag Sᶜ + X := by
    rw [← seventh_complete S, add_le_add_iff_left]
    exact enough
  have cyc : Cycles k (seventhBag Sᶜ + X) := by
    have all : AllLetters k (seventhBag Sᶜ + X) :=
      fun z h => (Multiset.mem_add.mp h).elim (seventh_letters sd _ z) (letters _)
    apply Interval.cycles_below_threshold hk all (by rwa [Multiset.card_add])
    rw [Multiset.sum_add, sum, ← Multiset.sum_add, seventh_complete]
    exact Boundary.cycle_sum (by decide) _
  exact .inr (marked_lengths hk.ne' pp least jump (distinct _) (seventh_letters (dvd_refl _) _)
    cyc miss size)

end ConductorDescent.SmallNorm
