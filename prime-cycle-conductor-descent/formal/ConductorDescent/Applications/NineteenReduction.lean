module

public import ConductorDescent.Applications.BinaryDescent
public import ConductorDescent.Applications.NativeTests
import ConductorDescent.Applications.PrimePowerPairs
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Boundary.Roots

/-!
# Two finite tests at length nineteen

For a power of five, normalization and binary descent leave two finite
comparisons. One uses the residues modulo five, the other the
full counts of a normalized pair over the fifth roots.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Group G] [Fintype G]

/-- An unnormalized pair over a power of five yields a solution to the
native count equations if the modular comparison gives binary supports. -/
theorem native_counts_of_five_power {n h : ℕ} (hc : Fintype.card G + 1 = h * 5)
    (hb : BinarySupport G) (hp : (legendrePairs (5 ^ (n + 1)) G).Nonempty) :
    ∃ e f : G → Fin 5, FlatCounts e f h := by
  obtain ⟨⟨A, B⟩, hAB⟩ := hp
  have hd : 5 ∣ Fintype.card G + 1 := by rw [hc]; exact dvd_mul_left _ _
  obtain ⟨a, b, _, _, hm⟩ := normalize_prime_power Nat.prime_five hd hAB
  obtain ⟨⟨C, D⟩, hCD⟩ := descend_to_five hb ⟨_, hm⟩
  have hζ := Boundary.root_primitive 5 (by decide)
  obtain ⟨e, he⟩ := row_exponents hζ hCD.1.1
  obtain ⟨f, hf⟩ := row_exponents hζ hCD.1.2.1
  refine ⟨e, f, (normalized_iff_flat_counts Nat.prime_five hζ hc e f).mp ?_⟩
  have hC : C = powerRow _ e := funext he
  have hD : D = powerRow _ f := funext hf
  rw [← hC, ← hD]
  exact hCD

/-- For groups satisfying the binary support test, nonexistence over
every positive power of five is equivalent to the native exclusion. -/
theorem every_power_iff_native {h : ℕ} (hc : Fintype.card G + 1 = h * 5)
    (hb : BinarySupport G) :
    (∀ n, legendrePairs (5 ^ (n + 1)) G = ∅) ↔ ¬ ∃ e f : G → Fin 5, FlatCounts e f h := by
  constructor
  · rintro hem ⟨e, f, hef⟩
    have hp := (normalized_iff_flat_counts Nat.prime_five
      (Boundary.root_primitive 5 (by decide)) hc e f).mpr hef
    have he : legendrePairs 5 G = ∅ := by simpa using hem 0
    exact Set.notMem_empty _ (he ▸ hp.1)
  · intro hn n
    exact Set.eq_empty_of_forall_notMem (fun P hP =>
      hn (native_counts_of_five_power hc hb ⟨P, hP⟩))

end ConductorDescent
