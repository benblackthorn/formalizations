module

public import Cyc22EraseFlatHalf

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
open scoped BigOperators Classical
open Split (layer component)
open Split.Dyad (chi)

variable {q : ℂ} {M : Finset K11} {R C : Finset G} {h w : G → ℂ}

/-- Multiplicity function of the dilated key set. -/
@[expose] def sample (M : Finset K11) (d : K11) := tick M (fun x => d*x)

/-- Indicator of a nonzero residue. -/
@[expose] def support (t : K11) : ℤ := if t = 0 then 0 else 1

/-- Character sum over all nonzero keys. -/
@[expose] def common (q : ℂ) := ∑ t, (support t : ℂ) * chi q t

theorem common_ne (hq : IsPrimitiveRoot q 22) : common q ≠ 0 := by
  intro z
  have impossible : support 1 ≠ support 0 := by decide
  exact impossible ((flat_weight hq support z).1 1)

private abbrev Pattern (M : Finset K11) : Prop :=
  ∀ y : K11, y ≠ 0 → y ≠ 1 →
    (∀ t, sample M (-y) t = sample M (1-y) t) ∨
    (∀ t, sample M (-y) t + sample M (1-y) t = support t)

private theorem quad_pattern : Pattern quads := by decide
private theorem nonquad_pattern : Pattern nonquads := by decide

theorem matching (half : M = quads ∨ M = nonquads)
    {y : K11} (z : y ≠ 0) (o : y ≠ 1) :
    freq q M (-y) = freq q M (1-y) ∨ freq q M (-y) + freq q M (1-y) = common q := by
  have cert : Pattern M := by
    rcases half with rfl|rfl
    · exact quad_pattern
    · exact nonquad_pattern
  have signal (d : K11) : (∑ t, (sample M d t : ℂ) * chi q t) = freq q M d :=
    tick_value M (fun x => d*x) (chi q)
  rcases cert y z o with same|join
  · left
    rw [← signal (-y), ← signal (1-y)]
    exact Finset.sum_congr rfl (fun t _ => by rw [same t])
  · right
    rw [← signal (-y), ← signal (1-y), ← Finset.sum_add_distrib, common]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [← add_mul, ← Int.cast_add, join t]

theorem at_gap (hq : IsPrimitiveRoot q 22)
    (wide : Wide R) (e : EmptyRows R) (c : Columns C) (line : Lines q R C h w)
    (half : layer R true = quads ∨ layer R true = nonquads)
    {y : K11} (hy : y ∈ holes C) (z : y ≠ 0) (o : y ≠ 1) :
    freq q (layer R true) (-y) + freq q (layer R true) (1-y) = common q := by
  rcases matching (q := q) half z o with same | join
  · have bad := right_line hq e c line hy
    rw [← same, ← add_mul] at bad
    exact (mul_ne_zero (right_centre hq e c line)
      (frequency_ne hq wide.1 wide.2 (-y)) bad).elim
  · exact join

theorem collide (hq : IsPrimitiveRoot q 22) {l m : K11}
    (cross : freq q M (-l) * freq q M (1-m) = freq q M (-m) * freq q M (1-l))
    (hl : freq q M (-l) + freq q M (1-l) = common q)
    (hm : freq q M (-m) + freq q M (1-m) = common q) :
    freq q M (-l) = freq q M (-m) := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (common_ne hq)
  calc
    _ = (freq q M (-m) + freq q M (1-m)) * freq q M (-l) -
        (freq q M (-l) + freq q M (1-l)) * freq q M (-m) := by
          rw [hm,hl,mul_sub]
    _ = freq q M (-l) * freq q M (1-m) - freq q M (-m) * freq q M (1-l) := by ring
    _ = _ := by rw [cross, sub_self, mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
end
