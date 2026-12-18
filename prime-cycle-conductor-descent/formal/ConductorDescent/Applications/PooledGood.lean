module

public import ConductorDescent.Applications.PooledAdmissible
public import ConductorDescent.Applications.PooledReading
import ConductorDescent.Applications.PooledChain
import ConductorDescent.Applications.PooledIncidence
import ConductorDescent.Applications.PlaneRead

/-!
# Every occupied bin passes the simultaneous tests

A product appearing alone in the list would be the only merged
product. With two products a singleton at each of their four ends
would give too few incidences. The other rejection on two products
is the common-endpoint test.
-/

public section

namespace ConductorDescent.Pooled

variable {u v : Word} {x : List ℕ} {d : Fin 25} {t : ℕ}

private theorem Reading.many (h : Reading u v x t) (ha : Admissible u v) (hd : d ≠ 0)
    (hp : 0 < (retained x t (edges x d.val)).length) :
    2 ≤ (merged u v d).card := by
  obtain ⟨e, he⟩ := List.length_pos_iff_exists_mem.mp hp
  have hn : 0 < (merged u v d).card := Finset.card_pos.mpr
    ⟨e, by rw [h.merged_eq, List.mem_toFinset]; exact he⟩
  exact (ha.two d hd).resolve_left hn.ne'

theorem Reading.good (h : Reading u v x t) (ha : Admissible u v) (hd : d ≠ 0) :
    (bad x (edges x d.val)).testBit t ≠ true := by
  intro hb
  obtain ⟨h₁, h₂, h₃⟩ := thresholds x t (edges x d.val)
  have hl := h.merged_le d
  simp only [bad, Nat.testBit_or, Bool.or_eq_true, bit_omit, ne_eq, h₁, h₂, h₃] at hb
  rcases hb with ⟨hp, hn⟩ | ⟨hp | hp, hn⟩
  · exact hn ((h.many ha hd hp).trans hl)
  · have hc := h.many ha hd (by omega)
    have he := h.single_count (d := d) hp.2
    have ht := ha.three d hd
    omega
  obtain ⟨e, he, ht⟩ := Plane.union_iff.mp hp
  obtain ⟨f, hf, hg⟩ := Plane.union_iff.mp ht
  exact h.no_mismatch ha hd (by omega) he hf hg

end ConductorDescent.Pooled
