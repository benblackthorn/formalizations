module

public import ConductorDescent.NineMotion.Unequal.Residual.Support
public import ConductorDescent.NineMotion.Unequal.Residual.Checked
public import ConductorDescent.NineMotion.Capacity.Sites

/-!
# Every matching product meets every demand

If a site a participates at lag t then t+a belongs to the
opposite mask. Thus t+a−b is occupied for every site b. The
number of compatible sites bounds the true multiplicity,
which in turn is at least the indicated demand.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open Triples Finset Pentagon.Binary

variable {i t r u d : ℕ} {B A : Part}

private theorem compatible_bit (h : Match i B A) (ht : t < 29) (x : ZMod 29)
    (hx : x+t ∈ B) (s : List ℕ) (hs : ∀ b ∈ s, b < 29 ∧ (b : ZMod 29) ∈ A) :
    (compatible x.val s).testBit (slot t i) = true := by
  induction s with
  | nil =>
    rw [compatible, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, slot]
    have := h.index
    omega
  | cons b s ih =>
    obtain ⟨hb, ha⟩ := hs b (by simp)
    rw [compatible, Nat.testBit_and, Bool.and_eq_true, shifted, OddCatalog.small_eq,
      pack_bit h.index ht]
    refine ⟨h.in_support (Nat.mod_lt _ (by decide)) ?_, ih (fun j hj => hs j (by simp [hj]))⟩
    apply differenceCount_pos.mpr
    refine mem_differenceSet.mpr ⟨_, ha, _, hx, ?_⟩
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val,
      add_comm x, add_sub_assoc]

private theorem capacity_bound (h : Match i B (Capacity.smallMask u d)) (ht : t < 29) :
    differenceCount B (Capacity.smallMask u d) t ≤
      tally (slot t i) (capacity (Capacity.sites u d)) := by
  rw [overlap, capacity, Capacity.tally_sites]
  apply card_le_card
  intro x hx
  obtain ⟨ha, hb⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨ha, compatible_bit h ht x hb _ ?_⟩
  intro b he
  rwa [Capacity.sites, List.mem_filter, List.mem_range, Capacity.small_bit] at he

private theorem required (h : Match i B A) (ht : t < 29) (hr : r < 5)
    (hd : (demand r).testBit (slot t i) = true) : r ≤ differenceCount B A t := by
  rw [demand, pack_bit h.index ht, Nat.testBit_or, Bool.or_eq_true,
    atCount_bit h.index ht (by omega), atCount_bit h.index ht (by omega)] at hd
  have := h.combined t
  omega

private theorem thresholds (k : Fin 8) :
    (4 ≤ k.val → k.val.testBit 2 = true) ∧
    (3 ≤ k.val → k.val.testBit 2 = true ∨
      k.val.testBit 0 = true ∧ k.val.testBit 1 = true) ∧
    (2 ≤ k.val → k.val.testBit 2 = true ∨ k.val.testBit 1 = true) ∧
    (1 ≤ k.val → (k.val.testBit 2 = true ∨ k.val.testBit 1 = true) ∨
      k.val.testBit 0 = true) := by decide +revert

private theorem no_deficit (h : Match i B (Capacity.smallMask u d)) (ht : t < 29) :
    ¬ (deficit (Capacity.sites u d)).testBit (slot t i) = true := by
  let n := tally (slot t i) (capacity (Capacity.sites u d))
  have hb : n < 8 := (Capacity.tally_bound _ _).trans_lt (by
    rw [capacity, List.length_map, Capacity.sites_length, h.small]
    decide)
  obtain ⟨h₄, h₃, h₂, h₁⟩ := thresholds ⟨n, hb⟩
  have hc := capacity_bound h ht
  simp only [deficit, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    outside_bit, binary_bit]
  rintro (((⟨hd, _, he⟩ | ⟨hd, _, he⟩) | ⟨hd, _, he⟩) | ⟨hd, _, he⟩)
  · exact he (h₄ ((required h ht (by decide) hd).trans hc))
  · exact he (h₃ ((required h ht (by decide) hd).trans hc))
  · exact he (h₂ ((required h ht (by decide) hd).trans hc))
  exact he (h₁ ((required h ht (by decide) hd).trans hc))

theorem Match.excluded (h : Match i B (Capacity.smallMask u d))
    (hu : 33 ≤ u) (hv : u < 183) (hd : 0 < d) (he : d < 29) : False := by
  apply not_feasible hu hv hd he i
  rw [feasible, outside_bit, and_iff_right h.index]
  intro hx
  obtain ⟨t, ht, ht'⟩ := deficit_hit hx
  exact no_deficit h ht ht'

end ConductorDescent.NineMotion.Unequal
