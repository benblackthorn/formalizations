module

public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.HighPowers
import ConductorDescent.Applications.LabelBound
import ConductorDescent.Applications.PowerStability

/-!
# Stabilization from one bounded alphabet

The number of pentagons on each completed row bounds the number
of phases needed for simultaneous approximation. One finite
inclusion can therefore be iterated through all higher powers.
-/

public section

namespace ConductorDescent

theorem stable_powers {N r b m : ℕ} [NeZero N] (hc : N + 1 = r * 5)
    (hm : b + 1 ≤ m) (hd : 4 ^ (r - 1) < 5 ^ m)
    (hb : normalizedPairs (5 ^ m) (CyclicTime N) ⊆ normalizedPairs (5 ^ b) (CyclicTime N))
    {a : ℕ} (ha : b ≤ a) :
    normalizedPairs (5 ^ a) (CyclicTime N) = normalizedPairs (5 ^ b) (CyclicTime N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ha
  induction n with
  | zero => rw [zero_add]
  | succ n ih =>
    refine Set.Subset.antisymm ?_ (normalized_subset_of_dvd (Nat.pow_dvd_pow 5 ha))
    rintro ⟨A, B⟩ hw
    rw [Nat.succ_add] at hw
    have hp := split_of_normalized (r := r) (by simpa only [CyclicTime,
      Fintype.card_multiplicative, ZMod.card] using hc) hw
    obtain ⟨d, hpos, hle, h, he⟩ := hp.cyclic_short_angles hc
    have ht := lower_by_tilt (n := n) hm hb hp
      (joint_alphabet.mpr ⟨hw.1.1, hw.1.2.1⟩) he.compatible.rows hpos (hle.trans_lt hd)
    obtain ⟨hu, hv⟩ := joint_alphabet.mp ht
    have heq := hp.normalized hu hv
    rwa [ih (by omega)] at heq

end ConductorDescent
