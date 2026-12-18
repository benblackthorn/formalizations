module

public import ConductorDescent.NineMotion.EndsWeights
public import ConductorDescent.NineMotion.InteriorProfile
public import ConductorDescent.Applications.MiddleSteady

/-!
# The two inner masks in each row

Suppose both rows have span three and all four interior levels
are occupied. Unless there is a short comparison, each uses
one pentagon with at most one pentagon left over. Exchange rows
to put two single pentagons first.
-/

public section

namespace ConductorDescent.NineMotion

open Motion HeightFactors MiddleMasks Finset

/-- A comparison on four masks with at most five pentagons in total. -/
@[expose]
def InteriorComparison : Prop :=
  ∃ (S T U V : Finset (ZMod 29)) (p q : ℕ),
    ProductSize S T 1 1 ∧ ProductSize U V p q ∧ p + q ≤ 3 ∧
    ∀ d, profile S T d + profile U V d = 0

variable {U V : Heights} {A B : CyclicTime 29 → ℂ} {a b : ℤ}

private theorem middle (h : Occupied U a)
    (hp : Partition 6 (completedRow A) (completed U)) :
    ProductSize (sites U (a + 1)) (sites U (a + 2)) (weight U (a + 1)) (weight U (a + 2)) ∧
      weight U (a + 1) + weight U (a + 2) = inside U a 3 := by
  have hx := member.mpr h.1
  have hy := member.mpr h.2
  constructor
  · refine ⟨level_size hp hx, level_size hp hy, ?_, ?_⟩
    · rw [five_weight hp, five_weight hp]
      split_ifs <;> omega
    rw [disjoint_left]
    intro i hi hj
    have := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    omega
  have hi : inner U a 3 = {a + 1, a + 2} := by
    ext d
    rw [inner, mem_filter, mem_insert, mem_singleton]
    constructor
    · intro hd
      omega
    rintro (rfl | rfl)
    · exact ⟨hx, by omega⟩
    exact ⟨hy, by omega⟩
  rw [inside, hi, sum_insert (by rw [mem_singleton]; omega), sum_singleton]

private theorem arrange {S T X Y : Finset (ZMod 29)} {p q r s : ℕ}
    (hx : ProductSize S T p q) (hy : ProductSize X Y r s)
    (hk : p + q + (r + s) ≤ 5)
    (hc : ∀ d, profile S T d + profile X Y d = 0) : InteriorComparison := by
  have hp := hx.first.pos
  have hq := hx.second.pos
  have hr := hy.first.pos
  have hs := hy.second.pos
  by_cases h : p + q = 2
  · obtain rfl : p = 1 := by omega
    obtain rfl : q = 1 := by omega
    exact ⟨S, T, X, Y, r, s, hx, hy, by omega, hc⟩
  obtain rfl : r = 1 := by omega
  obtain rfl : s = 1 := by omega
  exact ⟨X, Y, S, T, p, q, hy, hx, by omega, fun d => by rw [add_comm]; exact hc d⟩

theorem at_three (hf : Frame A B U V 5) (hu : Band U a 3) (hv : Band V b 3)
    (hx : Occupied U a) (hy : Occupied V b) :
    ShortComparison ∨ InteriorComparison := by
  by_cases hn : ShortComparison
  · exact Or.inl hn
  obtain ⟨hp, hi⟩ := middle hx hf.rows.1
  obtain ⟨hq, hj⟩ := middle hy hf.rows.2
  exact Or.inr (arrange hp hq (by rw [hi, hj]; exact (five_inside hn hf hu hv).1)
    (middle_profile (hf.counts 0) hu hv))

end ConductorDescent.NineMotion
