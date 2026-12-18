module

public import ConductorDescent.NineMotion.Capacity.Sites

/-!
# Eliminating every initial envelope

The last possible child address would need another child, so
no child can contain the true support. Thus all four selected
lags on an exceptional support must occur. This requires twenty
incidences where the two factors allow at most eighteen. The
same last-address argument now handles every initial chain.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

open Pentagon.Binary Triples

/-- Two products with combined multiplicity at least five on E. -/
structure Pool (E B D : Part) (u d v e : ℕ) : Prop where
  left : Side E B u d
  right : Side E D v e
  covers : ∀ x ∈ E, 5 ≤ differenceCount B (smallMask u d) x +
    differenceCount D (smallMask v e) x

variable {i j t k u d v e : ℕ} {E B D : Part}

private theorem Side.one (h : Side E B u d) (hi : i < 28981) (hg : 172 ≤ i)
    (hn : ¬ pass.testBit i = true) (hs : E ⊆ read support i) (ht : Pick i t) :
    jump.testBit i = true ∧ differenceCount B (smallMask u d) t ≤ 2 := by
  have hl := sites_length u d
  have hc := single hi hg hn (h.qualifies hi ht hs) (hl.le.trans h.upper)
    (no_violation h.small h.positive h.unit _)
  exact ⟨hc.1, (h.charge hi ht hs).trans hc.2⟩

private theorem Side.total (h : Side E B u d) (hi : i < 43) (hs : E ⊆ read support i) :
    tally i (charges (sites u d)) + tally (i+43) (charges (sites u d)) +
      tally (i+86) (charges (sites u d)) + tally (i+129) (charges (sites u d)) ≤ 9 := by
  have hu : i < 28981 := by omega
  obtain ⟨t, ht⟩ := pick hu
  exact collective hi (h.qualifies hu ht hs) ((sites_length _ _).le.trans h.upper)
    (no_violation h.small h.positive h.unit _)

private theorem forward (hi : i < 28981) (hs : E ⊆ read support i) (ht : Pick i t)
    (ha : (t : ZMod 29) ∉ E) (hl : ¬ (lost k).testBit i = true) :
    E ⊆ read support (i+k) := by
  intro x hx
  have hn : x.val ≠ t := fun he => ha (by rwa [← he, ZMod.natCast_zmod_val])
  exact mem_read.mpr (keep_bit hi ht x.val_lt hn hl (mem_read.mp (hs hx)))

private theorem Pool.next (h : Pool E B D u d v e) (hi : i < 28981)
    (hg : 172 ≤ i) (hn : ¬ pass.testBit i = true) (hs : E ⊆ read support i) :
    (i < 688 ∧ E ⊆ read support (i+172)) ∨
      (860 ≤ i ∧ i < 28980) ∧ E ⊆ read support (i+1) := by
  obtain ⟨t, ht⟩ := pick hi
  obtain ⟨hj, ha⟩ := h.left.one hi hg hn hs ht
  have hb := (h.right.one hi hg hn hs ht).2
  have hm : (t : ZMod 29) ∉ E := by
    intro he
    have := h.covers _ he
    omega
  exact (jump_bit hi hj).imp (fun h => ⟨h.1, forward hi hs ht hm h.2⟩)
    (fun h => ⟨h.1, forward hi hs ht hm h.2⟩)

private theorem Pool.no_child (h : Pool E B D u d v e) (hl : 172 ≤ i) (hi : i < 860)
    (hs : E ⊆ read support i) : False := by
  let children := (Finset.range 860).filter fun j => 172 ≤ j ∧ E ⊆ read support j
  have hm : i ∈ children := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hl, hs⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image children id ⟨i, hm⟩
  obtain ⟨hu, hb, he⟩ := Finset.mem_filter.mp hk
  rw [Finset.mem_range] at hu
  have hn : ¬ pass.testBit k = true := fun h => (not_le_of_gt hu) (pass_bit _ h).1
  rcases h.next (by omega) hb hn he with ⟨ha, hy⟩ | ⟨ha, _⟩
  · have hf := hmax (k+172)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hy⟩)
    simp only [id_eq] at hf
    omega
  omega

private theorem Pool.branch (h : Pool E B D u d v e) (hi : i < 172)
    (hs : E ⊆ read support i) :
    5 ≤ tally i (charges (sites u d)) + tally i (charges (sites v e)) := by
  have hu : i < 28981 := by omega
  obtain ⟨t, ht⟩ := pick hu
  have hm : (t : ZMod 29) ∈ E := by
    by_contra ha
    exact h.no_child (i := i+172) (by omega) (by omega)
      (forward hu hs ht ha (branch_jump hi))
  exact (h.covers _ hm).trans
    (Nat.add_le_add (h.left.charge hu ht hs) (h.right.charge hu ht hs))

private theorem copied (hi : i < 129) (hs : E ⊆ read support i) :
    E ⊆ read support (i+43) := by
  intro x hx
  exact mem_read.mpr (support_copy hi x.val_lt (mem_read.mp (hs hx)))

private theorem Pool.excluded (h : Pool E B D u d v e) (hi : i < 43)
    (hs : E ⊆ read support i) : False := by
  have hs₁ : E ⊆ read support (i+43) := copied (by omega) hs
  have hs₂ : E ⊆ read support (i+86) := copied (i := i+43) (by omega) hs₁
  have hs₃ : E ⊆ read support (i+129) := copied (i := i+86) (by omega) hs₂
  have h₀ := h.branch (by omega) hs
  have h₁ := h.branch (by omega) hs₁
  have h₂ := h.branch (by omega) hs₂
  have h₃ := h.branch (by omega) hs₃
  have ha := h.left.total hi hs
  have hb := h.right.total hi hs
  omega

theorem Pool.impossible (h : Pool E B D u d v e) (hj : j < 12554)
    (hn : (seed j).card = 9) (he : E ⊆ (seed j)ᶜ) : False := by
  obtain ⟨i, hl, hi, hs⟩ := start hj hn
  let initialRows := (Finset.range 28981).filter fun k => 860 ≤ k ∧ E ⊆ read support k
  have hm : i ∈ initialRows :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hl, he.trans hs⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image initialRows id ⟨i, hm⟩
  obtain ⟨hu, hb, hy⟩ := Finset.mem_filter.mp hk
  rw [Finset.mem_range] at hu
  have hp : ¬ pass.testBit k = true := by
    intro hp
    obtain ⟨_, a, ha, hw⟩ := pass_bit _ hp
    apply h.excluded ha
    intro x hx
    exact mem_read.mpr (within_bit hu hw x.val_lt (mem_read.mp (hy hx)))
  rcases h.next hu (by omega) hp hy with ⟨ha, _⟩ | ⟨ha, hz⟩
  · omega
  have hf := hmax (k+1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hz⟩)
  simp only [id_eq] at hf
  omega

end ConductorDescent.NineMotion.Capacity
