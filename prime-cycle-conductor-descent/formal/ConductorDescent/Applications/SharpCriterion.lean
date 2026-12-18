module

public import ConductorDescent.Applications.SharpData
public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.SharpParity

/-!
# The digits of a counterexample over the 125th roots

If all normalized pairs over the 25th roots use only fifth roots,
a counterexample at the next power supplies five digits per row
and two residue functions satisfying the pattern and parity tests.
-/

public section

namespace ConductorDescent

open SharpData

theorem impure_digits
    (hb : normalizedPairs 25 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24))
    {A B : CyclicTime 24 → ℂ} (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24))
    (hn : (A, B) ∉ normalizedPairs 5 (CyclicTime 24)) :
    ∃ (u v : Fin 5 → Fin 25) (f g : Fin 25 → Fin 5), Pattern u v ∧ Parity u v f g := by
  have ht := split_of_normalized (r := 5) (n := 2) (by simp [CyclicTime]) hp
  have hs := sharp_of_impure hb hp hn
  obtain ⟨ζ, hz, hζ, _⟩ := hs.2.2
  obtain ⟨s⟩ := cycle_slots ht.2.2.1 (dvd_refl 5)
  obtain ⟨r⟩ := cycle_slots ht.2.2.2.1 (dvd_refl 5)
  obtain ⟨u, hu⟩ := of_slots hζ hp.1.1 s
  obtain ⟨v, hv⟩ := of_slots hζ hp.1.2.1 r
  exact ⟨u, v, signs ζ A, signs ζ B, pattern hζ hz hb hp hn hs ht hu hv,
    parity hζ hp hs hu hv⟩

end ConductorDescent
