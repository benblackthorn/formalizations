module

public import ConductorDescent.Statements.RangeCounts
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Interval.EndpointRows
public import ConductorDescent.Further.Range.FullBlocks
import ConductorDescent.Further.Range.Outside

/-!
# Every splitting of a short uniform row has the same lengths
-/

public section

namespace ConductorDescent

open Boundary ConductorDescent.Interval Interval.Time Further.Range Finset
open scoped Classical

universe u

variable {k p r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

variable {X : Multiset ℂ} {U : List CycleData}

theorem Decomposes.restrict_lengths {P : ℕ → Prop}
    (h : Decomposes k X U) (hp : ∀ c ∈ U, P c.1) : LengthCycles k P X := by
  induction U generalizing X with
  | nil => rw [h.2]; exact .nil
  | cons c U ih =>
    obtain ⟨cp, cd, ca, Y, rfl, tail⟩ := Decomposes.cons_iff.mp h
    rw [List.forall_mem_cons] at hp
    exact .cons _ _ cp cd ca hp.1 (ih tail hp.2)

private theorem image_budget (h : Uniform k r X) : (powerImage r X).card * r ≤ X.card := by
  induction h with
  | nil => simp [powerImage]
  | @cons s a sp _ _ eq Y _ ih =>
    subst s
    have sub : powerImage r (cycleBag r a + Y) ⊆ insert (a ^ r) (powerImage r Y) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
      rcases Multiset.mem_add.mp hx with h | h
      · exact mem_insert.mpr (Or.inl (cycle_power sp h))
      exact mem_insert_of_mem (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ h))
    have le := Nat.mul_le_mul_right r ((card_le_card sub).trans (card_insert_le _ _))
    rw [Nat.succ_mul] at le
    rw [Multiset.card_add, card_cycleBag]
    omega

/-- An s-cycle with s different from r would have s distinct rth powers.
There are fewer than p such powers in the entire multiset. -/
theorem Decomposes.agree (h : Decomposes k X U) (hk : k ≠ 0) (least : p = k.minFac)
    (rp : r.Prime) (rd : r ∣ k) (cyc : Uniform k r X) (short : X.card < p ^ 2) :
    ∀ c ∈ U, c.1 = r := by
  have few : (powerImage r X).card < p := by
    by_contra! high
    have le := Nat.mul_le_mul high (least.trans_le (Nat.minFac_le_of_dvd rp.two_le rd))
    rw [sq] at short
    exact (not_le_of_gt short) (le.trans (image_budget cyc))
  intro c hc
  obtain ⟨cp, cd, ca⟩ := h.1 _ hc
  exact (Nat.prime_dvd_prime_iff_eq cp rp).mp
    (force_prime hk least few cp cd ca (h.part hc))

theorem LagLists.bounds (range : LargeRange k p (Fintype.card G)) (ha : IsRow k A)
    {L : G → List CycleData} (h : LagLists k A B L) : Limits k p A B := by
  obtain ⟨_, least, lo, _, small⟩ := range
  exact ⟨odd_of_least least (by omega), least, lo, small, ha, fun t ne => (h t ne).cycles⟩

theorem uniform_row_lengths :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B → ∀ L, LagLists k A B L →
    ∀ U, SignedPacking k A U → ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ ∀ c ∈ U, c.1 = r := by
  intro G _ _ k p range A B ha _ L split U hu
  have lim := split.bounds range ha
  obtain ⟨hk, least, lo, size, small⟩ := range
  have short := small.short lo
  rcases hu with ⟨_, h⟩ | ⟨_, X, eq, h⟩
  · obtain ⟨r, rp, rd, cyc⟩ := completed_blocks_uniform lim h.cycles
    refine ⟨r, rp, rd, h.agree (by omega) least rp rd cyc ?_⟩
    rw [card_rowBag, Fintype.card_option]
    omega
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_cons] at len
  have sub : X ≤ rowBag A := by rw [eq, ← Multiset.singleton_add]; exact le_add_self
  obtain ⟨r, rp, rd, cyc⟩ := full_blocks lim h.cycles (by omega) sub
  exact ⟨r, rp, rd, h.agree (by omega) least rp rd cyc (by omega)⟩

theorem uniform_row_lengths_statement : UniformRowLengths.{u} := uniform_row_lengths

end ConductorDescent
