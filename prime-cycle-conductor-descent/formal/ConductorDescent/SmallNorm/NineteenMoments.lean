module

public import ConductorDescent.SmallNorm.ElevenMoments
import ConductorDescent.SmallNorm.BlockFamilies
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.OddLengths
import ConductorDescent.SmallNorm.Forty

/-!
# Testing the literal companions at nineteen

The eleven-block leaves a single extra period which vanishes
at the selected pentagon sites. With three pentagons there are
at most four labels modulo the thirty-fifth roots, so sparsity
removes all possible long periods at once.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {G : Type u} [CommGroup G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ}

theorem exclude_eleven_at_nineteen (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 19)
    (pair : (A, B) ∈ legendrePairs k G) (l : Three k 5 7 7 (rowBag A))
    (three : S.card = 3) (r : Two k 5 11 Y) (eq : rowBag B = seventhBag S + Y) :
    False := by
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have ep : Nat.Prime 11 := by decide
  have all := companion_moment ho.pos pair.1 pair.2.1
    (eleven_lengths ho least size pair l three r eq)
    (l.periods ho.pos fp sp sp (.inl rfl) (.inr (.inl rfl)) (.inr (.inl rfl)) A)
  rw [eq] at all
  have h := moment_remove all (r.periods ho.pos fp ep (.inl rfl) (.inr (.inr rfl)) B)
  obtain ⟨_, _, _, hb, _, _, rfl⟩ := r
  have legal := seventh_letters (dvd_refl 7) S
  have test := eleven_pentagon (letter_ne_zero ho.pos.ne' hb) legal eq h
  have odd : Odd (Fintype.card G) := by rw [size]; decide
  have cop : Nat.Coprime 5 77 := by decide
  have sd : 7 ∣ 77 := by decide
  have ed : 11 ∣ 77 := by decide
  have nd := (seventh_block S).1
  have len := (seventh_card S).trans three
  exact (em _).elim (base_pentagon ho.pos odd hb cop sd ep ed legal nd len eq test)
    (other_pentagon ho odd hb cop sd ep ed legal nd len eq test)

private theorem lengths (hk : 0 < k) (least : 5 = k.minFac) (h : Cycles k Y) :
    LengthCycles k (fun i => i.Prime ∧ 5 ≤ i ∧ i ≤ k) Y := by
  induction h with
  | nil => exact .nil
  | cons q a qp qd ha _ ih =>
    exact .cons q a qp qd ha ⟨qp, least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd),
      Nat.le_of_dvd hk qd⟩ ih

theorem four_rectangle (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 19)
    (pair : (A, B) ∈ legendrePairs k G) (l : Three k 5 7 7 (rowBag A))
    (r : Three k 5 5 5 Y) (eq : rowBag B = seventhBag S + Y) :
    RectangleLaw (moment B (seventhBag S)) := by
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have f : Nat.Prime 5 ∧ 5 ≤ 5 ∧ 5 ≤ k := ⟨fp, le_rfl, Nat.le_of_dvd ho.pos l.1⟩
  have s : Nat.Prime 7 ∧ 5 ≤ 7 ∧ 7 ≤ k := by
    obtain ⟨_, _, _, _, tail, _⟩ := l
    exact ⟨sp, by decide, Nat.le_of_dvd ho.pos tail.1⟩
  have all := companion_moment ho.pos pair.1 pair.2.1
    (fun t ne => lengths ho.pos least (five_lags ho least size.le pair t ne))
    (l.periods ho.pos fp sp sp f s s A)
  rw [eq] at all
  have h := moment_remove all (r.periods ho.pos fp fp fp f f f B)
  apply sparse_rectangle (b := k) h _ (seventh_letters (by decide) S)
  · rw [eq]
    exact extra_labels (by decide) (r.labels fp fp fp (by decide) (by decide) (by decide))
  intro i hi nf ns
  refine ⟨hi.1, ?_, hi.2.2⟩
  have check : ∀ j : Fin 11, j.val.Prime → 5 ≤ j.val → j.val = 5 ∨ j.val = 7 := by decide
  by_contra! low
  exact (check ⟨i, low⟩ hi.1 hi.2.1).elim nf ns

end ConductorDescent.SmallNorm
