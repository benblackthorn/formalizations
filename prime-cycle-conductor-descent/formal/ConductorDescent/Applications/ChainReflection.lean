module

public import ConductorDescent.Applications.SharedEndpoint
public import ConductorDescent.Applications.ReflectedCounts
import ConductorDescent.Applications.TwoEqualMasks
import ConductorDescent.Applications.EdgeCount
import ConductorDescent.Applications.SlotDivisibility

/-!
# Reflections forbidden by a chain of two products

A reflected middle mask would permit cancellation of that
common mask. Similarly, if the outer masks were reflections
of one another, one could cancel a common outer mask.
In either case two indicators of the same size would remain.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ} {a L : ℕ} {z u v w : ℂ}

private theorem pair_counts (hs : SplitPair 6 A B) (hl : 5 ∣ L) (hz : z ≠ 1)
    {p q : ℂ × ℂ} (hd : p ≠ q) (ha : blockBin A L z = {p, q})
    (hb : blockBin B L z = ∅) (d : ZMod 29) :
    5 ∣ differenceCount (physicalBlock A L p.1) (physicalBlock A L p.2) d +
      differenceCount (physicalBlock A L q.1) (physicalBlock A L q.2) d := by
  obtain ⟨t, rfl⟩ := neg_surjective d
  have he := physical_bins hs hl (Multiplicative.ofAdd t) hz
  rw [empty_bin hb, add_zero] at he
  refine dvd_trans he (dvd_of_eq ?_)
  simp only [physicalBlock, labelBlock, Function.comp_apply]
  rw [edge_count (fun x => A x ^ L) t p, edge_count (fun x => A x ^ L) t q,
    occurrences, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [edge_iff, ha, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> grind

theorem chain_reflection (hp : (A, B) ∈ normalizedPairs (5 ^ (a + 1)) (CyclicTime 29))
    (hl : 5 ∣ L) (hz : z ≠ 1) (ha : blockBin A L z = {(u, v), (v, w)})
    (hb : blockBin B L z = ∅) (h : ZMod 29) :
    reflectedMask h (physicalBlock A L v) ≠ physicalBlock A L v ∧
      reflectedMask h (physicalBlock A L u) ≠ physicalBlock A L w := by
  obtain ⟨hd, hu, hv, hw⟩ := chain_data hp hl hz ha hb
  have hs := split_of_normalized (r := 6) (by simp [CyclicTime, ZMod.card]) hp
  have hc := pair_counts hs hl hz hd ha hb
  have he := (shared_endpoint hp hl hz ha hb).1
  constructor
  · intro hm
    apply two_equal_masks hu (he.trans (reflected_size h _).symm) hv
    intro d
    have hh := reflect_table h (physicalBlock A L v) (physicalBlock A L w) d
    rw [hm] at hh
    rw [hh]
    exact hc d
  intro hm
  apply two_equal_masks hv (reflected_size h _).symm hw
  intro d
  have hh := reflect_table h (physicalBlock A L u) (physicalBlock A L v) d
  rw [hm] at hh
  rw [hh, Nat.add_comm]
  exact hc d

end ConductorDescent
