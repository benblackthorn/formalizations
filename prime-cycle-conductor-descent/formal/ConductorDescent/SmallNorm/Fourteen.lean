module

public import ConductorDescent.SmallNorm.FivePartitions
public import ConductorDescent.SmallNorm.Labels
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.Agreements
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.Interval.ListCycles

/-!
# The two seven-cycles at order fourteen

The companion has two pentagons and a four-set. The available labels
leave only lengths five and seven in the corrected lists. Their total
weight forces six pentagons, which cannot account for all agreements
in the first row.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k : ℕ} {X Y : Multiset ℂ} {S : Finset (Fin 7)}
  {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- Fewer than eleven labels modulo the thirty-fifth roots exclude
the other possible prime lengths. -/
theorem lengths_35 (hk : 0 < k) (least : 5 = k.minFac) (cyc : Cycles k X)
    (few : (powerImage 35 X).card < 11) : LengthCycles k (fun q => q = 5 ∨ q = 7) X := by
  apply restrict_lengths hk cyc (Nat.le_of_lt_succ few)
  intro r rp rd cond
  rcases cond with dv | small
  · rcases rp.dvd_mul.mp (show r ∣ 5 * 7 from dv) with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 5)).mp h)
    exact .inr ((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 7)).mp h)
  have := Nat.minFac_le_of_dvd rp.two_le rd
  have := prime_to_sixteen rp (by omega) (by omega)
  omega

/-- The number of cycles of each length bounds the subgroup counts. -/
theorem counts_35 (hk : 0 < k) (h : LengthCycles k (fun q => q = 5 ∨ q = 7) X) :
    ∃ a b : ℕ, X.card = 5 * a + 7 * b ∧ powerCount 5 1 X ≤ 5 * a + b ∧
      powerCount 7 1 X ≤ a + 7 * b := by
  induction h with
  | nil => exact ⟨0, 0, by simp [powerCount]⟩
  | cons r z rp _ hz ok _ ih =>
    obtain ⟨a, b, len, five, seven⟩ := ih
    rw [Multiset.card_add, card_cycleBag, powerCount_add, powerCount_add]
    rcases ok with rfl | rfl
    · have full := powerCount_le 5 1 (cycleBag 5 z)
      rw [card_cycleBag] at full
      have := powerCount_other hk.ne' (by decide : Nat.Prime 7) rp (by decide) 1 hz
      exact ⟨a + 1, b, by omega⟩
    have full := powerCount_le 7 1 (cycleBag 7 z)
    rw [card_cycleBag] at full
    have := powerCount_other hk.ne' (by decide : Nat.Prime 5) rp (by decide) 1 hz
    exact ⟨a, b + 1, by omega⟩

private theorem two_sevens (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 14)
    (pair : (A, B) ∈ legendrePairs k G) (first : Two k 7 7 (rowBag A))
    (rest : Two k 5 5 Y) (eq : rowBag B = seventhBag S + Y) : False := by
  have sp : Nat.Prime 7 := by decide
  have fp : Nat.Prime 5 := by decide
  have left := first.labels sp sp (by decide : 7 ∣ 35) (by decide)
  have right : (powerImage 35 (rowBag B)).card ≤ 3 := by
    rw [eq]
    exact extra_labels (by decide) (rest.labels fp fp (by decide) (by decide))
  have cap (t : G) (ne : t ≠ 1) : powerCount 7 1 (rowBag (correctedList A B t)) ≤ 6 := by
    have few := lag_labels ho.pos (A := A) (B := B) pair.1 pair.2.1 left right t
    obtain ⟨a, b, len, _, bound⟩ := counts_35 ho.pos
      (lengths_35 ho.pos least (five_lags ho least (by omega) pair t ne) (by omega))
    rw [corrected_length, size] at len
    omega
  have total := agreements_limit ho.pos (A := A) (B := B) pair.1 pair.2.1 7 cap
  have other := agreements_lower 7 (rowBag B)
  rw [card_rowBag] at other
  obtain ⟨_, _, a, _, b, _, form⟩ := first
  have h := agreements_add 7 (cycleBag 7 a) (cycleBag 7 b)
  rw [agreements_cycle sp, agreements_cycle sp, ← form] at h
  omega

/-- Through order fourteen only the punctured case at twelve remains. -/
theorem through_fourteen (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 14)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    Fintype.card G = 12 ∧ Two k 5 7 (rowBag A) ∧
      ∃ a ∈ roots k, ∃ S : Finset (Fin 7), S.card = 3 ∧
        rowBag (phase a B) = punctures 5 (seventhBag S) := by
  obtain ⟨_, layout, a, ha, S, part, form⟩ := five_partitions ho least (by omega) pair zero
  have l := card_rowBag A
  have r := card_rowBag (phase a B)
  have cases := part.size
  rcases form with ⟨Y, h, eq⟩ | marked
  · rw [eq, Multiset.card_add, seventh_card] at r
    have : Fintype.card G = 14 ∧ Two k 5 5 Y := by
      rcases h with h | h | h | h | h | h
      · have : Fintype.card G ≠ 13 := by unfold FiveEven FiveOdd at layout; omega
        exact ⟨by omega, h.2⟩
      all_goals omega
    have first : Two k 7 7 (rowBag A) := by
      rcases layout with (h | h | h | h | h) | odd
      · omega
      · omega
      · exact h.2
      · omega
      · omega
      unfold FiveOdd at odd
      omega
    exact (two_sevens ho least this.1 (phase_second ho.pos pair ha) first this.2 eq).elim
  rcases marked with ⟨eq, option⟩ | ⟨_, _, _, h⟩ | h
  · have first : Two k 5 7 (rowBag A) := by
      rcases layout with (h | h | h | h | h) | odd
      · omega
      · exact h.2
      · omega
      · omega
      · omega
      unfold FiveOdd at odd
      omega
    exact ⟨by omega, first, a, ha, Sᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, eq⟩
  all_goals omega

end ConductorDescent.SmallNorm
