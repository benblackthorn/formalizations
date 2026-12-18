module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.ListCycles

/-!
# Four copies of one

For least prime five, each copy of one in a union of prime cycles
costs at least five letters. With at most one spare letter, the cycles
are all base pentagons. Thus a sum of minus four through seventeen
letters uses exactly sixteen nonidentity fifth roots.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {X : Multiset ℂ}

private theorem tight (ho : Odd k) (least : 5 = k.minFac) (cyc : Cycles k X) :
    5 * X.count 1 ≤ X.card ∧
      (X.card ≤ 5 * X.count 1 + 1 → X.card = 5 * X.count 1 ∧ AllLetters 5 X) := by
  induction cyc with
  | nil => simp [AllLetters]
  | @cons q a qp qd ha Y _ ih =>
    have lo := Nat.minFac_le_of_dvd qp.two_le qd
    obtain ⟨i, odd⟩ := ho.of_dvd_nat qd
    have nd : (cycleBag q a).Nodup :=
      Multiset.Nodup.map (cycle_entry_injective qp (letter_ne_zero ho.pos.ne' ha)) univ.nodup
    have one := Multiset.nodup_iff_count_le_one.mp nd 1
    rw [Multiset.card_add, card_cycleBag, Multiset.count_add]
    refine ⟨by omega, ?_⟩
    intro size
    obtain rfl : q = 5 := by omega
    have mem : (1 : ℂ) ∈ cycleBag 5 a := Multiset.count_pos.mp (by omega)
    obtain ⟨eq, letters⟩ := ih.2 (by omega)
    refine ⟨by omega, ?_⟩
    intro z hz
    rcases Multiset.mem_add.mp hz with h | h
    · exact (cycle_power qp h).trans ((cycle_power qp mem).symm.trans (one_pow 5))
    exact letters _ h

theorem four_ones (ho : Odd k) (least : 5 = k.minFac) (legal : AllLetters k X)
    (size : X.card ≤ 17) (sum : X.sum = -4) :
    X.card = 16 ∧ ∀ z ∈ X, z ≠ 1 ∧ z ^ 5 = 1 := by
  let Y := Multiset.replicate 4 (1 : ℂ) + X
  have letters : AllLetters k Y := by
    intro z hz
    rcases Multiset.mem_add.mp hz with base | h
    · rw [(Multiset.mem_replicate.mp base).2]
      exact one_pow k
    exact legal _ h
  have len : Y.card = 4 + X.card := by simp [Y]; omega
  have count : Y.count 1 = 4 + X.count 1 := by simp [Y]; omega
  have zero : Y.sum = 0 := by simp [Y, sum]; ring
  have split := Interval.cycles_below_threshold ho.pos letters
    (Interval.below_threshold ho least (.inr (.inl ⟨rfl, by omega⟩))) zero
  obtain ⟨_, fixed⟩ := tight ho least split
  obtain ⟨eq, roots⟩ := fixed (by omega)
  refine ⟨by omega, ?_⟩
  intro z hz
  refine ⟨?_, roots _ (Multiset.mem_add.mpr (.inr hz))⟩
  rintro rfl
  have := Multiset.count_pos.mpr hz
  omega

/-- Applied to a lag function, the same conclusion specifies exactly
how many shifts have a second projected cycle. -/
theorem four_at_lags {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 18) (f : G → ℂ)
    (point : ∀ t : G, t ≠ 1 → f t = 0 ∨ f t ∈ roots k)
    (sum : ∑ t ∈ univ.erase 1, f t = -4) :
    let T := (univ.erase 1).filter fun t => f t ≠ 0
    T.card = 16 ∧ ∀ t ∈ T, f t ≠ 1 ∧ f t ^ 5 = 1 := by
  let T := (univ.erase 1).filter fun t => f t ≠ 0
  let X := T.val.map f
  have card : X.card = T.card := Multiset.card_map _ _
  have legal : AllLetters k X := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨mem, nz⟩ := mem_filter.mp ht
    exact (point _ (mem_erase.mp mem).1).resolve_left nz
  have small : X.card ≤ 17 := by
    have bound : T.card ≤ (univ.erase (1 : G)).card := card_filter_le _ _
    rw [card_erase_of_mem (mem_univ _), card_univ] at bound
    omega
  have eq : X.sum = -4 := (sum_filter_of_ne fun _ _ ne => ne).trans sum
  obtain ⟨len, prop⟩ := four_ones ho least legal small eq
  exact ⟨card.symm.trans len, fun t ht => prop _ (Multiset.mem_map_of_mem _ ht)⟩

end ConductorDescent.SmallNorm
