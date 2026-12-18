module

public import ConductorDescent.SmallNorm.OddFive
import ConductorDescent.SmallNorm.FifteenGroup
import ConductorDescent.SmallNorm.Confined
import ConductorDescent.SmallNorm.OddLengths
import ConductorDescent.SmallNorm.PentagonTest
import ConductorDescent.SmallNorm.SingleTail

/-!
# Fifteen sites at least prime five

One pentagon and one seven-block sit beside the three marked
letters. Confinement puts the pentagon among the thirty-fifth
roots. The two isolated sites on that pentagon then contradict
the time moments forced by the lag cycles.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {G : Type u} [Fintype G] {k : ℕ} {A B : G → ℂ}

private theorem pentagon_root {S : Finset (Fin 7)} {b c : ℂ}
    (hk : 0 < k) (hb : b ∈ roots k) (three : S.card = 3)
    (eq : rowBag B = seventhBag S + (cycleBag 5 b + cycleBag 7 c))
    (same : Confined 35 B) : b ^ 35 = 1 := by
  have len := (seventh_card S).trans three
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < (seventhBag S).card by omega)
  have hit : b ∈ cycleBag 5 b := cycle_mem (by decide) (letter_ne_zero hk.ne' hb) rfl
  have first : b ∈ rowBag B := by
    rw [eq]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hit)))
  have second : x ∈ rowBag B := by rw [eq]; exact Multiset.mem_add.mpr (.inl hx)
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp first
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp second
  rw [← hi, same i j, hj]
  exact seventh_letters (by decide) S x hx

private theorem exclude_fifteen [CommGroup G] (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 15) (pair : (A, B) ∈ legendrePairs k G)
    (l : Three k 5 5 5 (rowBag A)) {S : Finset (Fin 7)} (three : S.card = 3)
    {Y : Multiset ℂ} (r : Two k 5 7 Y) (eq : rowBag B = seventhBag S + Y) : False := by
  have lags := mixed_lengths ho least (.inl size) pair (.inl rfl) l three r eq
  have same := literal_fifteen ho.pos least pair.1 pair.2.1 l three r eq lags
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have law : RectangleLaw (moment B (seventhBag S)) := by
    have all := companion_moment ho.pos pair.1 pair.2.1 lags
      (l.periods ho.pos fp fp fp (.inl rfl) (.inl rfl) (.inl rfl) A)
    rw [eq] at all
    have step := moment_remove all (r.periods ho.pos fp sp (.inl rfl) (.inr rfl) B)
    exact fun _ hv _ hd _ he w _ => rectangle_period step hv hd he w
  obtain ⟨_, _, b, hb, _, _, rfl⟩ := r
  have test (c : ℂ) : PentagonLaw 7 b c (moment B (seventhBag S)) := by
    intro w hw _ v hv _ d hd e he
    have nb := letter_ne_zero ho.pos.ne' hb
    exact law _ (pentagon_quotient hw hv nb) _ hd _ he w (pentagon_nonzero nb hw)
  exact base_pentagon ho.pos (by rw [size]; decide) hb (by decide : Nat.Coprime 5 7)
    (dvd_refl _) sp (dvd_refl _) (seventh_letters (dvd_refl _) S) (seventh_block _).1
    ((seventh_card S).trans three) eq (test _) (pentagon_root ho.pos hb three eq same)

/-- Neither row can vanish at fifteen sites. -/
theorem five_at_15 [Group G] (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 15) (pair : (A, B) ∈ legendrePairs k G) :
    rowSum A ≠ 0 := by
  intro zero
  obtain ⟨_, _, ha, _, _, forms⟩ := odd_five_rows ho least (.inl size) pair zero
  obtain ⟨_, l, three, _, r, eq⟩ := forms.resolve_right (by intro h; omega)
  let : IsCyclic G := cyclic_fifteen size
  let : CommGroup G := IsCyclic.commGroup
  exact exclude_fifteen ho least size (phase_second ho.pos pair ha) l three r eq

end ConductorDescent.SmallNorm
