module

public import ConductorDescent.Applications.PooledBits

/-!
# Choices at one nonzero class

For fixed totals x and y in the two rows, the positive counts
s and t determine one subinterval. Its index is s(y+1)+t.
Changing the location to be queried leaves that index unchanged.
-/

public section

namespace ConductorDescent.Pooled

/-- A family of tables with the same valid range at each location. -/
structure Common (T : ℕ → ℕ × ℕ × ℕ) : Prop where
  bounded : ∀ j, Bounded (T j)
  width : ∀ j, (T j).1 = (T 0).1

/-- A simultaneous reading of the slot counts at some allocation. -/
@[expose]
def Realizes (T : ℕ → ℕ × ℕ × ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ u, ∀ j, Read (T j) u (c j)

/-- Append successive families without changing location. -/
@[expose]
def withSections (T : ℕ → ℕ → ℕ × ℕ × ℕ) (n j : ℕ) : ℕ × ℕ × ℕ :=
  sections (fun i => T i j) n

/-- A choice of the two totals, followed by all ways to split them. -/
@[expose]
def splitTotals (x y : ℕ) (T : ℕ → ℕ × ℕ × ℕ) (j : ℕ) : ℕ × ℕ × ℕ :=
  let C := T (j - 4)
  if j < 4 then sections (fun s => sections (fun t =>
    uniform C.1 (entry j x y s t)) (y + 1)) (x + 1)
  else sections (fun _ => C) ((x + 1) * (y + 1))

variable {T : ℕ → ℕ × ℕ × ℕ} {F : ℕ → ℕ → ℕ × ℕ × ℕ} {c : ℕ → ℕ}
    {x y s t i n : ℕ}

theorem common_sections (h : ∀ i, Common (F i)) (n : ℕ) : Common (withSections F n) := by
  exact ⟨fun j => bounded_sections (fun i => (h i).bounded j) _,
    fun j => equal_sections (fun i => (h i).width j) _⟩

theorem realize_sections (h : ∀ i, Common (F i)) (hi : i < n)
    (hr : Realizes (F i) c) : Realizes (withSections F n) c := by
  obtain ⟨u, hu⟩ := hr
  refine ⟨(withSections F i 0).1 + u, fun j => ?_⟩
  rw [← (common_sections h i).width j]
  exact Read.sections_at (fun a => (h a).bounded j) hi (hu j)

private theorem matrix_width (f : ℕ → ℕ → ℕ) (x y w : ℕ) :
    (sections (fun s => sections (fun t => uniform w (f s t)) y) x).1 = w * (x * y) := by
  rw [width_sections (w := w * y) (fun s =>
    width_sections (f := fun t => uniform w (f s t)) (w := w) (fun _ => rfl) y),
    Nat.mul_assoc, Nat.mul_comm y x]

theorem Common.splitTotals (h : Common T) (x y : ℕ) : Common (Pooled.splitTotals x y T) := by
  have hw (j : ℕ) : (Pooled.splitTotals x y T j).1 = (T 0).1 * ((x + 1) * (y + 1)) := by
    simp only [Pooled.splitTotals]
    split
    · rw [matrix_width, h.width]
    rw [width_sections (fun _ => h.width (j - 4))]
  refine ⟨fun j => ?_, fun j => (hw j).trans (hw 0).symm⟩
  simp only [Pooled.splitTotals]
  split
  · exact bounded_sections (fun _ => bounded_sections (fun _ => bounded_uniform _ _) _) _
  exact bounded_sections (fun _ => h.bounded _) _

private theorem matrix_read (f : ℕ → ℕ → ℕ) (hs : s ≤ x) (ht : t ≤ y)
    {w u : ℕ} (hu : u < w) :
    Read (sections (fun s => sections (fun t => uniform w (f s t)) (y + 1)) (x + 1))
      (w * (s * (y + 1) + t) + u) (f s t) := by
  have h₁ := Read.sections_at (f := fun i => uniform w (f s i))
    (fun _ => bounded_uniform _ _) (Nat.lt_succ_of_le ht) (read_uniform hu _)
  have h₂ := Read.sections_at (f := fun i =>
    sections (fun a => uniform w (f i a)) (y + 1))
    (fun _ => bounded_sections (fun _ => bounded_uniform _ _) _)
    (Nat.lt_succ_of_le hs) h₁
  rw [matrix_width, width_sections (w := w) (fun _ => rfl), ← Nat.add_assoc,
    ← Nat.mul_add] at h₂
  exact h₂

theorem realize_split (h : Common T) (hr : Realizes T c) (hs : s ≤ x) (ht : t ≤ y) :
    Realizes (splitTotals x y T)
      (fun j => if j < 4 then entry j x y s t else c (j - 4)) := by
  obtain ⟨u, hu⟩ := hr
  refine ⟨(T 0).1 * (s * (y + 1) + t) + u, fun j => ?_⟩
  simp only [splitTotals]
  split
  · rw [h.width]
    exact matrix_read _ hs ht (hu 0).lt
  have hi : s * (y + 1) + t < (x + 1) * (y + 1) := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right (y + 1) hs
    omega
  have he := Read.sections_at (f := fun _ => T (j - 4)) (fun _ => h.bounded _) hi
    (hu (j - 4))
  rw [width_sections (fun _ => h.width (j - 4))] at he
  exact he

end ConductorDescent.Pooled
