module

public import ConductorDescent.SmallNorm.ThreePentagons
import ConductorDescent.SmallNorm.OddLengths
import ConductorDescent.Interval.PowerImages

/-!
# Excluding three punctured pentagons at nineteen

Complete the punctured blocks by the three missing roots inside
the time moment. Choose an inverse pair of fifth roots whose
seventh powers avoid the label of the seven-block. The three marked coordinates are distinct, so the
symmetric three-column test applies.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {G : Type u} [CommGroup G] [Fintype G] {A B : G → ℂ}
  {k : ℕ} {S : Finset (Fin 7)} {D : Multiset ℂ} {c : ℂ}

private theorem complete (legal : AllLetters 7 D) (B : G → ℂ) :
    moment B (D + punctures 5 D) ∈ periodGroup G (fun i => i = 5 ∨ i = 7) := by
  induction D using Multiset.induction_on with
  | empty =>
    have eq : moment B (0 + punctures 5 0) = 1 := by
      funext z
      simp [punctures, moment, targets]
    rw [eq]
    exact Subgroup.one_mem _
  | cons a D ih =>
    rw [punctures_cons, Multiset.cons_add, add_left_comm D, ← Multiset.cons_add,
      recover_puncture (by decide)]
    exact moment_union
      (full_moment (by decide : 0 < 7) (.inl rfl) (by decide)
        (legal a (Multiset.mem_cons_self _ _)))
      (ih (fun x hx => legal _ (Multiset.mem_cons_of_mem hx)))

theorem three_punctures (size : Fintype.card G = 19)
    (law : RectangleLaw (moment B D)) (F : SevenFrame D false)
    (nd : D.Nodup) (three : D.card = 3) (eq : rowBag B = punctures 5 D + cycleBag 7 c) :
    False := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp three
  have root (a) (h : a ∈ ({x, y, z} : Multiset ℂ)) : a ∈ roots 7 := F.legal _ h
  have hx := root x (by simp)
  have hy := root y (by simp)
  have hz := root z (by simp)
  have diff : x ≠ y ∧ x ≠ z := by
    have := (Multiset.nodup_cons.mp nd).1
    simpa using this
  have distinct {b : ℂ} (hb : b ∈ roots 7) (ne : x ≠ b) : x ^ 5 ≠ b ^ 5 :=
    fun h => ne (equal_powers (by decide : Nat.Coprime 5 7) (by decide) h
      ((show x ^ 7 = 1 from hx).trans (show b ^ 7 = 1 from hb).symm))
  have form : rowBag B = cycleBag 7 c + (puncture 5 x + (puncture 5 y + puncture 5 z)) := by
    rw [eq, add_comm]
    simp [punctures]
  obtain ⟨L, X, Y, Z, part, l, first, second, third⟩ := four_blocks form
  obtain ⟨w, test, hw, out⟩ := base_probe c
  have pow : w ^ 35 = 1 := letter_of_dvd (by decide) hw
  apply symmetric_test size law test F part _ (a := x) (b := y) (c := z)
    (by rw [first]; exact tested_puncture hx)
    (by rw [second]; exact tested_puncture hy)
    (by rw [third]; exact tested_puncture hz)
    ((show x ^ 35 = 1 from letter_of_dvd (by decide) hx).trans pow.symm)
    (distinct hy diff.1) (distinct hz diff.2)
  intro d hd
  apply profile_miss F.legal test.left test.right hd
  rw [l]
  intro a ha
  rw [cycle_power (by decide) ha, inv_inv, inv_pow]
  exact ⟨out.2.1.symm, out.2.2.symm, out.2.1.symm, out.2.2.symm⟩

theorem punctured_rectangle (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 19) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 7 7 (rowBag A)) (triple : DifferenceTriple S) (hc : c ∈ roots k)
    (eq : rowBag B = punctures 5 (seventhBag S) + cycleBag 7 c) :
    RectangleLaw (moment B (seventhBag S)) := by
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have all := companion_moment ho.pos pair.1 pair.2.1
    (punctured_lengths ho least size.le pair (.inr rfl) l eq)
    (l.periods ho.pos fp sp sp (.inl rfl) (.inr rfl) (.inr rfl) A)
  obtain ⟨F⟩ := triple_frame triple
  have sum := moment_union (complete F.legal B) (full_moment ho.pos (.inr rfl) sp hc)
  rw [add_assoc, ← eq] at sum
  have h := moment_remove sum all
  exact fun _ hv _ hd _ he w _ => rectangle_period h hv hd he w

theorem exclude_punctured_nineteen (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 19) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 7 7 (rowBag A)) (triple : DifferenceTriple S) (hc : c ∈ roots k)
    (eq : rowBag B = punctures 5 (seventhBag S) + cycleBag 7 c) : False := by
  have law := punctured_rectangle ho least size pair l triple hc eq
  obtain ⟨F⟩ := triple_frame triple
  exact three_punctures size law F (seventh_block _).1 ((seventh_card _).trans triple.1) eq

end ConductorDescent.SmallNorm
