module

public import ConductorDescent.NineMotion.FoldTest
public import ConductorDescent.NineMotion.Radii

/-!
# Offsets from the least height

Translate the two supports independently. Their common span
and all their distances remain unchanged.
-/

public section

namespace ConductorDescent.NineMotion.Fold

open Motion HeightFactors Finset

/-- The list contains exactly the offsets from a lower endpoint. -/
structure Layout (L : List ℕ) (U : Heights) (a : ℤ) : Prop where
  distinct : L.Nodup
  at_level : ∀ i, i ∈ L ↔ a + i ∈ levels U
  lower : ∀ i, a ≤ U i

variable {L : List ℕ} {U : Heights} {a : ℤ} {w r s : ℕ}

theorem Layout.locate (h : Layout L U a) {d : ℤ} (hd : d ∈ levels U) :
    ∃ i ∈ L, a + (i : ℤ) = d := by
  obtain ⟨j, hj⟩ := member.mp hd
  have := h.lower j
  have he : a + ((d - a).toNat : ℤ) = d := by omega
  exact ⟨(d - a).toNat, (h.at_level _).mpr (by rwa [he]), he⟩

theorem Layout.total (h : Layout L U a) (f : ℤ → ℕ) :
    (L.map fun i : ℕ => f (a + i)).sum = ∑ d ∈ levels U, f d := by
  rw [← List.sum_toFinset _ h.distinct]
  apply sum_bij (fun (i : ℕ) _ => a + i)
  · exact fun i hi => (h.at_level i).mp (List.mem_toFinset.mp hi)
  · exact fun _ _ _ _ he => by omega
  · intro d hd
    obtain ⟨i, hi, he⟩ := h.locate hd
    exact ⟨i, List.mem_toFinset.mpr hi, he⟩
  exact fun _ _ => rfl

theorem Layout.length (h : Layout L U a) : L.length = (levels U).card := by
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, sum_const,
    smul_eq_mul] using h.total (fun _ => 1)

private theorem at_start (h : Layout L U a) (i d : ℕ) :
    i ∈ origins L d ↔ a + i ∈ starts (levels U) d := by
  rw [origins, List.mem_filter, List.contains_iff_mem, h.at_level, h.at_level, mem_starts,
    Int.natCast_add, add_assoc]

theorem Layout.overlap (h : Layout L U a) (d : ℕ) (f : ℤ → ℕ) :
    ((origins L d).map fun i : ℕ => f (a + i)).sum =
      ∑ b ∈ starts (levels U) d, f b := by
  rw [← List.sum_toFinset _ (show (origins L d).Nodup from h.distinct.filter _)]
  apply sum_bij (fun (i : ℕ) _ => a + i)
  · exact fun i hi => (at_start h i d).mp (List.mem_toFinset.mp hi)
  · exact fun _ _ _ _ he => by omega
  · intro b hb
    obtain ⟨i, _, he⟩ := h.locate (mem_starts.mp hb).1
    exact ⟨i, List.mem_toFinset.mpr ((at_start h i d).mpr (by rwa [he])), he⟩
  exact fun _ _ => rfl

theorem Layout.count (h : Layout L U a) (d : ℕ) :
    (origins L d).length = (starts (levels U) d).card := by
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, sum_const,
    smul_eq_mul] using h.overlap d (fun _ => 1)

theorem Layout.paid_eq (h : Layout L U a) {f : ℕ → ℕ}
    (he : ∀ i ∈ L, f i = weight U (a + i)) (d : ℕ) : paid L f d = charge U d := by
  have hs (i) (hi : i ∈ origins L d) :
      f (i + d) + f i = weight U (a + i + d) + weight U (a + i) := by
    obtain ⟨hx, hy⟩ := List.mem_filter.mp hi
    rw [he _ (List.contains_iff_mem.mp hy), he i hx, Int.natCast_add, add_assoc]
  unfold paid
  rw [List.map_congr_left hs]
  exact h.overlap d (fun b => weight U (b + d) + weight U b)

end ConductorDescent.NineMotion.Fold
