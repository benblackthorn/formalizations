module

public import ConductorDescent.Applications.PooledRepetition
public import ConductorDescent.Applications.PooledCodes
import ConductorDescent.Applications.PooledScale
import ConductorDescent.Applications.NormalizedIncidences
import ConductorDescent.Boundary.Roots

/-!
# A generator putting the support in the catalog

Use one primitive root to find the positive representatives.
After the covering calculation, raise the generator to the unit
returned by that calculation. The normalized rows are unchanged.
-/

public section

namespace ConductorDescent.Pooled

variable {A B : CyclicTime 29 → ℂ} {u u' : Word} {ζ : ℂ} {m : ℕ}

theorem marked_digits (hζ : IsPrimitiveRoot ζ 25) (h : MarkedRow A 5 ζ u) :
    Dilation.digits 25 ζ (labels A) = digits u := by
  have he (i : Fin 25) : ζ ^ i.val ∈ labels A ↔ i.val ∈ digits u := by
    have hg : ζ ^ i.val ∈ labels A ↔
        0 < occurrences (fun x => completedRow A x ^ 5) (SharpData.phase ζ i) := by
      rw [labels, Finset.mem_image, occurrences, Finset.card_pos]
      exact ⟨fun ⟨j, hj, he⟩ => ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩,
        fun ⟨j, hj⟩ => ⟨j, Finset.mem_filter.mp hj⟩⟩
    rw [hg, complete_count hζ h, ← number_pos]
    omega
  ext i
  rw [Dilation.digits, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => (he ⟨i, h.1⟩).mp h.2, fun hi =>
    ⟨digits_lt hi, (he ⟨i, digits_lt hi⟩).mpr hi⟩⟩

private theorem scaled_digits (hζ : IsPrimitiveRoot ζ 25) (hη : IsPrimitiveRoot (ζ ^ m) 25)
    (h : MarkedRow A 5 ζ u) (h' : MarkedRow A 5 (ζ ^ m) u') :
    digits u = (digits u').image (fun i => m * i % 25) := by
  rw [← marked_digits hζ h, ← marked_digits hη h']
  ext i
  simp only [Dilation.digits, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hx⟩
    have hh : (ζ ^ i) ^ 25 = 1 := Boundary.letter_pow hζ.pow_eq_one
    obtain ⟨j, hj, he⟩ := hη.eq_pow_of_pow_eq_one hh
    refine ⟨j, ⟨hj, by rwa [he]⟩, hζ.pow_inj (Nat.mod_lt _ (by decide)) hi ?_⟩
    rwa [← pow_eq_pow_mod _ hζ.pow_eq_one, pow_mul]
  rintro ⟨j, ⟨_, hj⟩, rfl⟩
  exact ⟨Nat.mod_lt _ (by decide), by rwa [← pow_eq_pow_mod _ hζ.pow_eq_one, pow_mul]⟩

private theorem initial (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 29))
    (hc : rowConductor A = 125) (hζ : IsPrimitiveRoot ζ 25) :
    ∃ u v, Presentation A B ζ u v ∧ (∃ i ∈ classes u v, ¬ 5 ∣ i) := by
  obtain ⟨s, r, u, v, hu, hv, _, _, ⟨j, hj⟩, _, _⟩ :=
    normalized_incidences (n := 0) hp hc hζ
  have h₁ : (u j).val ∈ digits u ∪ digits v :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hn : (u j).val ≠ 0 := fun he => hj (by rw [he]; exact dvd_zero _)
  refine ⟨u, v, ⟨hp, hζ, ⟨s, hu⟩, r, hv⟩, _, class_mem h₁ hn, ?_⟩
  unfold ab
  omega

theorem standard (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 29))
    (hc : rowConductor A = 125) :
    ∃ ζ u v x, Presentation A B ζ u v ∧ x ∈ catalog ∧ Listing u v x := by
  have hζ := Boundary.root_primitive 25 (by decide)
  obtain ⟨u, v, p, hu⟩ := initial hp hc hζ
  obtain ⟨x, hx, m, hm, he⟩ :=
    representative p.repeated.card (fun _ => class_bound) hu
  have hη := hζ.pow_of_coprime m (unit_bound hm).2
  obtain ⟨u', v', p', _⟩ := initial hp hc hη
  exact ⟨_, _, _, x, p', hx, listing_of_scaled hm hx he (scaled_digits hζ hη p.left p'.left)
    (scaled_digits hζ hη p.right p'.right)⟩

end ConductorDescent.Pooled
