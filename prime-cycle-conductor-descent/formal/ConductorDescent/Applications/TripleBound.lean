module

public import ConductorDescent.Applications.TripleReadback
public import ConductorDescent.Applications.TripleCoverage
import Mathlib.Data.Fintype.Powerset

/-!
# Counting a window of proposed first parts

The decoded trials cover all admissible placements. The
population count of their bit mask bounds the number of
distinct placements. Consecutive windows can be joined by
subadditivity, also for empty windows.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- The full ambient product, with no evaluation of its members. -/
@[expose]
noncomputable def ambient : Finset (Part × Part) := @Finset.univ _ (Fintype.ofFinite _)

theorem in_ambient (x : Part × Part) : x ∈ ambient :=
  @Finset.mem_univ _ (Fintype.ofFinite _) x

/-- Placements with prescribed candidate index in an interval. -/
@[expose]
noncomputable def interval (a w : ℕ) : Finset (Part × Part) := by
  classical
  exact ambient.filter fun x =>
    Admits x.1 x.2 ∧ ∃ p < w, seed (a + p) = x.1

/-- Bound activated below the failure sentinel. -/
@[expose]
def Bounded (a w n : ℕ) : Prop := n ≤ 42640 → (interval a w).card ≤ n

/-- Canonical placements of two parts of a ternary partition. -/
@[expose]
noncomputable def placements : Finset (Part × Part) := by
  classical
  exact ambient.filter fun x => Reduced x.1 ∧ Admits x.1 x.2

variable {a w n y m : ℕ} {x : Part × Part}

theorem mem_interval : x ∈ interval a w ↔
    Admits x.1 x.2 ∧ ∃ p < w, seed (a + p) = x.1 := by
  classical
  simp [interval, in_ambient]

theorem mem_placements : x ∈ placements ↔ Reduced x.1 ∧ Admits x.1 x.2 := by
  classical
  simp [placements, in_ambient]

theorem window (a w d k : ℕ) : Bounded a w (bound a w d k) := by
  unfold Bounded bound
  split
  · rename_i hs
    intro _
    let data := (Finset.range width).filter fun i => (kept a w d k).testBit i
    have hsub : interval a w ⊆ data.image (decoded a w d) := by
      rintro ⟨S, T⟩ h
      rw [mem_interval] at h
      have hh := h
      change Admits S T ∧ ∃ p < w, seed (a + p) = S at hh
      obtain ⟨ht, p, hp, rfl⟩ := hh
      obtain ⟨q, hq, hb, he⟩ := ht.kept hp hs
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hb⟩, he⟩
    rw [pop_count]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  intro h
  omega

theorem Bounded.append (ha : Bounded a w n) (hb : Bounded (a + w) y m) :
    Bounded a (w + y) (n + m) := by
  intro h
  have hs : interval a (w + y) ⊆ interval a w ∪ interval (a + w) y := by
    intro z hz
    rw [mem_interval] at hz
    rw [Finset.mem_union, mem_interval, mem_interval]
    obtain ⟨ht, p, hp, he⟩ := hz
    by_cases h₁ : p < w
    · exact .inl ⟨ht, p, h₁, he⟩
    refine .inr ⟨ht, p - w, by omega, ?_⟩
    rwa [show a + w + (p - w) = a + p by omega]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (ha (by omega)) (hb (by omega))))

theorem Bounded.replace (h : Bounded a w n) (he : n = m) : Bounded a w m :=
  he ▸ h

theorem block (a : ℕ) : Bounded a 1024 (series a 2) := by
  rw [series, series, series, zero_add, mul_zero, add_zero, mul_one]
  exact @Bounded.append a 512 (bound a 512 8 9) 512 (bound (a + 512) 512 8 9)
    (window a 512 8 9) (window (a + 512) 512 8 9)

theorem full_bound (h : Bounded 0 12554 42640) : placements.card ≤ 42640 := by
  refine le_trans (Finset.card_le_card ?_) (h le_rfl)
  intro z hz
  rw [mem_placements] at hz
  rw [mem_interval]
  obtain ⟨hr, ha⟩ := hz
  obtain ⟨i, hi, he⟩ := hr.cover
  exact ⟨ha, i, hi, by rwa [zero_add]⟩

end ConductorDescent.Triples
