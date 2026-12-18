module

public import ConductorDescent.Applications.PooledTable

/-!
# Reading an allocation in a concatenated table

The masks end at the declared width. Hence an earlier piece
cannot supply a set bit when reading a later one.
-/

public section

namespace ConductorDescent.Pooled

/-- No bit of either mask lies beyond the table. -/
@[expose]
def Bounded (a : ℕ × ℕ × ℕ) : Prop :=
  ∀ t, a.1 ≤ t → a.2.1.testBit t = false ∧ a.2.2.testBit t = false

/-- Both tests give the expected answers at one allocation. -/
structure Read (a : ℕ × ℕ × ℕ) (t n : ℕ) : Prop where
  lt : t < a.1
  present : a.2.1.testBit t = true ↔ 0 < n
  once : a.2.2.testBit t = true ↔ n = 1

variable {a b : ℕ × ℕ × ℕ} {t n i w : ℕ} {f g : ℕ → ℕ × ℕ × ℕ}

theorem bounded_uniform (w n : ℕ) : Bounded (uniform w n) := by
  intro i hi
  change w ≤ i at hi
  simp only [uniform]
  split_ifs <;> simp [Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr hi]

private theorem Bounded.join (ha : Bounded a) (hb : Bounded b) : Bounded (Pooled.join a b) := by
  intro i hi
  change a.1 + b.1 ≤ i at hi
  obtain ⟨hx, hy⟩ := ha i (by omega)
  obtain ⟨hu, hv⟩ := hb (i - a.1) (by omega)
  simp [Pooled.join, Nat.testBit_or, Nat.testBit_shiftLeft, hx, hy, hu, hv]

theorem bounded_sections (h : ∀ i, Bounded (f i)) (n : ℕ) : Bounded (sections f n) := by
  induction n with
  | zero => intro t _; simp [sections]
  | succ n ih => exact ih.join (h n)

theorem read_uniform (h : t < w) (n : ℕ) : Read (uniform w n) t n := by
  refine ⟨h, ?_, ?_⟩ <;> simp only [uniform] <;> split <;>
    simp [Nat.testBit_two_pow_sub_one, *]
  omega

private theorem Read.left (h : Read a t n) (b : ℕ × ℕ × ℕ) : Read (join a b) t n := by
  have hl := h.lt
  refine ⟨by change t < a.1 + b.1; omega, ?_, ?_⟩ <;>
    simp [join, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le.mpr hl, h.present, h.once]

private theorem Read.right (h : Read b t n) (ha : Bounded a) : Read (join a b) (a.1 + t) n := by
  obtain ⟨hx, hy⟩ := ha (a.1 + t) (by omega)
  refine ⟨Nat.add_lt_add_left h.lt a.1, ?_, ?_⟩ <;>
    simp [join, Nat.testBit_or, Nat.testBit_shiftLeft, hx, hy, h.present, h.once]

theorem Read.sections_at (hb : ∀ i, Bounded (f i)) (hi : i < w) (h : Read (f i) t n) :
    Read (sections f w) ((sections f i).1 + t) n := by
  induction w with
  | zero => omega
  | succ w ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he | rfl
    · exact (ih he).left _
    exact h.right (bounded_sections hb _)

theorem width_sections (hf : ∀ j, (f j).1 = w) (n : ℕ) :
    (sections f n).1 = w * n := by
  induction n with
  | zero => simp [sections]
  | succ n ih => simp only [sections, join, ih, hf, Nat.mul_succ]

theorem equal_sections (hf : ∀ j, (f j).1 = (g j).1) (n : ℕ) :
    (sections f n).1 = (sections g n).1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sections, join, ih, hf]

end ConductorDescent.Pooled
