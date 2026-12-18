module

public import ConductorDescent.Interval.TriangleCodes

/-!
# Extracting the position choices

On the remaining suffix of the row a chosen value can always be
moved to the first unassigned position. Each extraction removes one
occurrence, so the procedure works also with coincident triangles.
-/

public section

namespace ConductorDescent.Interval.Triangles


/-- The positions not yet assigned. -/
@[expose]
def rest (n : ℕ) : Finset (Fin 8) := Finset.univ.filter (fun x => n ≤ x.val)

/-- The letters still available. -/
@[expose]
noncomputable def bag (W : Fin 8 → ℂ) (n : ℕ) : Multiset ℂ :=
  (rest n).val.map W

/-- The next value and the bag that follows it. -/
theorem step (W : Fin 8 → ℂ) {n : ℕ} (h : n < 8) :
    bag W n = W ⟨n, h⟩ ::ₘ bag W (n + 1) := by
  have eq : rest n = insert (⟨n, h⟩ : Fin 8) (rest (n + 1)) := by
    ext i
    simp [rest, Fin.ext_iff]
    omega
  have ne : (⟨n, h⟩ : Fin 8) ∉ rest (n + 1) := by simp [rest]
  rw [bag, eq, Finset.insert_val_of_notMem ne, Multiset.map_cons]
  rfl

private theorem fixed (W : Fin 8 → ℂ) {n : ℕ} (h : n < 8) (j : Fin (8 - n)) :
    bag (W ∘ Equiv.swap ⟨n, h⟩ (atOffset n j)) n = bag W n := by
  let e := Equiv.swap (⟨n, h⟩ : Fin 8) (atOffset n j)
  have keep (i : Fin 8) : i ∈ rest n → e i ∈ rest n := by
    simp only [e, rest, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases a : i = ⟨n, h⟩
    · rw [a, Equiv.swap_apply_left]
      exact fun _ => Nat.le_add_right _ _
    by_cases b : i = atOffset n j
    · simp [b]
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    exact id
  have eq : (rest n).map e.toEmbedding = rest n := by
    ext i
    rw [Finset.mem_map]
    exact ⟨fun ⟨x, hx, hi⟩ => hi ▸ keep x hx,
      fun hi => ⟨e i, keep i hi, Equiv.swap_apply_self _ _ _⟩⟩
  exact (Multiset.map_map W e (rest n).val).symm.trans
    (congrArg (fun s : Finset (Fin 8) => s.val.map W) eq)

/-- Swap the next selected occurrence into position n. -/
theorem extract (W : Fin 8 → ℂ) {n : ℕ} (h : n < 8) {z : ℂ} {X : Multiset ℂ}
    (eq : bag W n = z ::ₘ X) :
    ∃ j : Fin (8 - n),
      let W' := W ∘ Equiv.swap ⟨n, h⟩ (atOffset n j)
      W' ⟨n, h⟩ = z ∧ bag W' (n + 1) = X := by
  have hit : z ∈ bag W n := eq ▸ Multiset.mem_cons_self _ _
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hit
  have lo : n ≤ i.val := by simpa [rest] using hi
  let j : Fin (8 - n) := ⟨i.val - n, by omega⟩
  have pos : atOffset n j = i := Fin.ext (Nat.add_sub_of_le lo)
  refine ⟨j, ?_⟩
  have moved := (fixed W h j).trans eq
  rw [step _ h] at moved
  constructor
  · simp [pos]
  · simpa only [Function.comp_apply, Equiv.swap_apply_left, pos, Multiset.cons_inj_right] using
      moved

end ConductorDescent.Interval.Triangles
