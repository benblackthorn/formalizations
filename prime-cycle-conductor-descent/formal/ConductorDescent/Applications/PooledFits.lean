module

public import ConductorDescent.Applications.PooledRows

/-!
# Totals and signed multiplicity

Summing the fibres of the six-index map gives the precise number
of slots in the signed list. Each occupied positive class costs
at least two slots beyond the two marks.
-/

public section

namespace ConductorDescent.Pooled

/-- Slot bounds at the mark and on each occupied signed class. -/
structure Repeated (u v : Word) : Prop where
  mark : ∀ r < 2, 0 < quantity u v r 0
  twice : ∀ i ∈ classes u v, 2 ≤ pair (quantity u v) 0 i + pair (quantity u v) 1 i

variable {u v : Word} {x : List ℕ}

theorem Positive.nodup_signed (h : Positive x) : (signed x).Nodup := by
  rw [signed, List.nodup_cons, List.nodup_append]
  refine ⟨?_, h.nodup, h.nodup.map_on ?_, ?_⟩
  · intro he
    rw [List.mem_append, List.mem_map] at he
    rcases he with he | ⟨i, hi, he⟩
    · exact (h.bound _ he).1.false
    have := h.bound _ hi
    omega
  · intro i hi j hj he
    have h₁ := h.bound _ hi
    have h₂ := h.bound _ hj
    omega
  intro i hi j hj
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  have h₁ := h.bound _ hi
  have h₂ := h.bound _ hk
  omega

private theorem sum_signed (W : ℕ → ℕ → ℕ) (r : ℕ) (x : List ℕ) :
    ((signed x).map (W r)).sum = W r 0 + used W r x := by
  simp only [signed, used, List.map_cons, List.map_append, List.map_map, List.sum_cons,
    List.sum_append, Function.comp_def]
  unfold pair
  rw [List.sum_map_add]

theorem Listing.six (h : Listing u v x) (r : ℕ) :
    quantity u v r 0 + used (quantity u v) r x = 6 := by
  have ht : Set.MapsTo (fun j => (row u v r j).val) ↑(Finset.univ : Finset (Fin 6))
      ↑(signed x).toFinset :=
    fun j _ => List.mem_toFinset.mpr
      (h.covers (r := r) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  rw [← sum_signed, ← List.sum_toFinset _ h.nodup_signed]
  exact (Finset.card_eq_sum_card_fiberwise ht).symm.trans (by simp)

theorem Repeated.fits (h : Repeated u v) (hx : Listing u v x) :
    Fits (quantity u v) x 5 5 :=
  ⟨hx.toPositive, h.mark, hx.six 0, hx.six 1,
    fun i hi => h.twice i (by rw [hx.classes_eq]; exact List.mem_toFinset.mpr hi)⟩

theorem Repeated.card (h : Repeated u v) : (classes u v).card ≤ 5 := by
  let x := (classes u v).toList
  have hx : Listing u v x := ⟨⟨Finset.nodup_toList _, fun _ hi =>
    class_bound (Finset.mem_toList.mp hi)⟩, (Finset.toList_toFinset _).symm⟩
  have hm := h.fits hx
  have hl := lower hm.twice
  have ha := hm.mark 0 (by decide)
  have hb := hm.mark 1 (by decide)
  have h₁ := hm.first
  have h₂ := hm.second
  rw [hx.classes_eq, List.toFinset_card_of_nodup hx.nodup]
  omega

end ConductorDescent.Pooled
