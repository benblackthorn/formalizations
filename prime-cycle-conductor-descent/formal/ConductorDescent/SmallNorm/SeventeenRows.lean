module

public import ConductorDescent.SmallNorm.OtherRow
import ConductorDescent.SmallNorm.OddLengths
import ConductorDescent.SmallNorm.HighAgreements
import ConductorDescent.SmallNorm.PuncturePowers
import ConductorDescent.SmallNorm.BlockLabels

/-!
# Confinement on seventeen sites

Both inventories at seventeen reduce to thirty-fifth roots after
translation. The conclusion holds without any lifting hypothesis.
The mixed row is treated by rectangles. For the other row compare
the number of agreements in its blocks with the change forced at
each of the sixteen nonidentity shifts.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ}

/-- Data shared by the two residual companions. -/
structure SeventeenRows (k : ℕ) (A B : G → ℂ) : Prop where
  first : Confined 35 A
  second : Confined 35 B
  lags : ∀ t, t ≠ 1 →
    LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t))

theorem seventeen_literal (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 17) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 5 7 (rowBag A)) (three : S.card = 3) (r : Two k 7 7 Y)
    (eq : rowBag B = seventhBag S + Y) : SeventeenRows k A B := by
  have sp : Nat.Prime 7 := by decide
  have sd : 7 ∣ 35 := by decide
  have lags := mixed_lengths ho least (.inr size) pair (.inr rfl) l three r eq
  have first := literal_seventeen ho.pos least pair.1 pair.2.1 l r eq lags
  have few : (powerImage 35 (rowBag B)).card ≤ 3 := by
    rw [eq]
    exact extra_labels sd (r.labels sp sp sd sd)
  obtain ⟨_, _, x, hx, y, hy, rfl⟩ := r
  have nx := letter_ne_zero ho.pos.ne' hx
  have ny := letter_ne_zero ho.pos.ne' hy
  obtain ⟨R⟩ := triangle_blocks sp sp sp sd sd sd one_ne_zero nx ny (seventh_block _) eq
  have bound (h) (good : NontrivialRatio h) : (directions 35 ![1, x, y] h).card < 5 :=
    (triangle_directions _ R.nz good).trans_lt (by decide)
  refine ⟨first, high_agreements ho.pos least pair.2.1 (by rw [size]; decide) few
    (fun t ne z diff => other_counts ho.pos least pair.1 pair.2.1 first R
      (by decide : ∀ i, ![7, 7, 7] i = 7) bound (lags t ne) diff) ?_, lags⟩
  have extra := agreements_add 35 (seventhBag S) (cycleBag 7 x + cycleBag 7 y)
  have rest := agreements_add 35 (cycleBag 7 x) (cycleBag 7 y)
  rw [agreements_constant (seventh_letters sd S), seventh_card, three] at extra
  rw [agreements_constant (fun _ h => (full_block sp nx).powered sd h),
    agreements_constant (fun _ h => (full_block sp ny).powered sd h),
    card_cycleBag, card_cycleBag] at rest
  rw [size, eq]
  omega

theorem seventeen_punctured (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 17) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 5 7 (rowBag A)) {b : ℂ} (hb : b ∈ roots k) (three : S.card = 3)
    (eq : rowBag B = punctures 5 (seventhBag S) + cycleBag 5 b) : SeventeenRows k A B := by
  have fp : Nat.Prime 5 := by decide
  have fd : 5 ∣ 35 := by decide
  have nb := letter_ne_zero ho.pos.ne' hb
  have lags := punctured_lengths ho least (by omega) pair (.inl rfl) l eq
  have first := punctured_seventeen ho.pos least pair.1 pair.2.1 l hb three eq lags
  have few : (powerImage 35 (rowBag B)).card ≤ 3 := by
    rw [eq]
    exact (labels_add _ _ _).trans ((Nat.add_le_add (punctured_labels _)
      (labels_cycle fp fd _)).trans (by decide))
  obtain ⟨_, ⟨R⟩, dirs, _, _⟩ := punctured_blocks fp fd nb three eq
  refine ⟨first, high_agreements ho.pos least pair.2.1 (by rw [size]; decide) few
    (fun t ne z diff => other_counts ho.pos least pair.1 pair.2.1 first R
      (by decide : ∀ i, ![5, 5, 5, 5] i = 5)
      (fun h good => (dirs h good).trans_lt (by decide)) (lags t ne) diff) ?_, lags⟩
  have extra := agreements_add 35 (punctures 5 (seventhBag S)) (cycleBag 5 b)
  have legal := punctures_letters fp (seventh_letters (dvd_refl 7) S)
  rw [agreements_constant legal,
    agreements_constant (fun _ h => (full_block fp nb).powered fd h),
    punctures_card fp, seventh_card, three, card_cycleBag] at extra
  rw [size, eq]
  omega

end ConductorDescent.SmallNorm
