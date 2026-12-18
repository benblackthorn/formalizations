module

public import ConductorDescent.Applications.LowInjection

/-!
# Visibility survives every placement

Time changes move the witnessing lag, and alphabet changes permute
the two digit directions. In particular a placed row of a checked
representative cannot have a mate supported on one nonzero digit.
-/

public section

namespace ConductorDescent.Nineteen.Low

variable {u : Word} {w : Coordinates}

private theorem move_direction {x y : ZMod 5} (h : Visible u x y)
    {a : ZMod 19} {b : ZMod 5} (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod 19) (s : Bool) :
    Visible (place u a b c s) (b*x) (b*y) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨t, ht, he⟩ := h
  have hm : ∀ k : ZMod 5, k ≠ 0 → ∀ d : ZMod 5, k⁻¹*(k*d) = d := by decide +kernel
  refine ⟨t/a, div_ne_zero ht ha, ?_⟩
  rwa [histogram u ha hb, histogram u ha hb, mul_div_cancel₀ _ ha, hm b hb, hm b hb]

private theorem swap_bins {x y : ZMod 5} (h : Visible u x y) : Visible u y x := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, h.symm⟩

private theorem both_directions {b : ZMod 5} (hb : b ≠ 0)
    (hx : Visible u (b*1) (b*4)) (hy : Visible u (b*2) (b*3)) : Both u := by
  have he : ∀ k : ZMod 5, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  rcases he b hb with rfl | rfl | rfl | rfl
  · exact ⟨hx, hy⟩
  · exact ⟨swap_bins hy, hx⟩
  · exact ⟨hy, swap_bins hx⟩
  exact ⟨swap_bins hx, swap_bins hy⟩

theorem placed_both (hu : Candidate u) (hw : w ∈ seats u) : Both (seated u w) := by
  obtain ⟨ha, hb⟩ := seat_nonzero hw
  exact both_directions hb (move_direction hu.both.1 ha hb _ _)
    (move_direction hu.both.2 ha hb _ _)

end ConductorDescent.Nineteen.Low
