module

public import ConductorDescent.Applications.PooledCounters
public import ConductorDescent.Applications.PooledProducts

/-!
# Reading a directed difference bin

The listed edges in a bin are exactly those between signed labels
having the specified difference. At the chosen bit, the active
ones give the actual set of merged products.
-/

public section

namespace ConductorDescent.Pooled

variable {u v : Word} {x : List ℕ} {r i j a t : ℕ}

theorem mem_edges :
    (r, i, j) ∈ edges x a ↔
      r < 2 ∧ i ∈ signed x ∧ j ∈ signed x ∧ (j + a) % 25 = i := by
  rw [edges, List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, h⟩
    dsimp only at h
    split at h
    · next he =>
      rw [List.contains_iff_mem] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by decide, he, hk, rfl⟩
    contradiction
  rintro ⟨hr, hi, hj, rfl⟩
  refine ⟨j, hj, ?_⟩
  dsimp only
  rw [ite_eq_left (List.contains_iff_mem.mpr hi)]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp

theorem Reading.merged_eq (h : Reading u v x t) (d : Fin 25) :
    merged u v d = (retained x t (edges x d.val)).toFinset := by
  ext ⟨s, a, b⟩
  rw [merged_iff, retained, List.mem_toFinset, List.mem_filter, mem_edges]
  constructor
  · rintro ⟨hs, ha, hb, he⟩
    exact ⟨⟨hs, h.covers ha, h.covers hb, he⟩, h.active hs ha hb⟩
  rintro ⟨⟨hs, ha, hb, he⟩, hm⟩
  obtain ⟨hu, hv⟩ := (h.active_bit hs ha hb).mp hm
  exact ⟨hs, hu, hv, he⟩

theorem Reading.merged_le (h : Reading u v x t) (d : Fin 25) :
    (merged u v d).card ≤ (retained x t (edges x d.val)).length := by
  rw [h.merged_eq]
  exact List.toFinset_card_le _

end ConductorDescent.Pooled
