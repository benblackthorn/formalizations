module

public import Cyc22CenteredMoments

/-! From normalized polynomial root certificates back to the original indexed seed. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

/-- Evaluate the sextic on even labels and the cubic on odd labels. -/
@[expose] def rowValue (j : Jet) (i : Fin 22) : F :=
  let z : F := i.val
  if i.val % 2 = 0 then
    z ^ 6 + j.u * z ^ 4 - j.v * z ^ 3 + j.w * z ^ 2 - j.A * z + j.B
  else z ^ 3 + j.E * z - j.J

/-- Monic quartic whose lower coefficients depend on the cubic term. -/
@[expose] def quartic (t z : F) : F :=
  z ^ 4 + t * z ^ 3 + (t ^ 2 + 6) * z ^ 2 + (t ^ 3 + 7 * t) * z +
    (t ^ 4 + 3 * t ^ 2 - 1)

/-- Displaced quartic with a signed linear correction and a common linear factor. -/
@[expose] def colValue (j : Jet) (i : Fin 22) : F :=
  let z := (i.val : F) - j.d
  let l := j.c * (z - j.r)
  z * (if i.val % 2 = 0 then quartic j.t z + l else quartic j.t z - l)

/-- Only the inclusion from polynomial roots to actual labels is consumed. -/
structure Readback (j : Jet) (p : Masks) : Prop where
  row : ∀ i, rowValue j i = 0 → i ∈ p.1
  col : ∀ i, colValue j i = 0 → i ∈ p.2

theorem row_at_seed (i : Fin 22) (hi : i ∈ Seed.rows) : rowValue normal i = 0 := by
  simp only [Seed.rows, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem col_at_seed (i : Fin 22) (hi : i ∈ Seed.cols) : colValue normal i = 0 := by
  simp only [Seed.cols, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem readback_eq {p : Masks} (hp : p ∈ shape 9 10)
    {j : Jet} (l : Lower j) (h : Higher j) (r : Readback j p) : p = Seed.seed := by
  rw [forced l h] at r
  obtain ⟨hu, hv⟩ := mem_shape.mp hp
  apply Prod.ext
  · change p.1 = Seed.rows
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact r.row i (row_at_seed i hi)
    · rw [hu]
      decide
  · change p.2 = Seed.cols
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact r.col i (col_at_seed i hi)
    · rw [hv]
      decide

/-- A statement of the missing valuation bridge, with both normalizations internal. -/
@[expose] def HasJet (p : Masks) : Prop :=
  ∃ (g : Spins) (j : Jet), Lower j ∧ Higher j ∧ Readback j (act g p)

theorem reaches_seed (q : C22ProjectiveRoot) {p : Masks}
    (hp : p ∈ centered q) (hj : HasJet p) : p ∈ block Seed.seed := by
  obtain ⟨g, j, l, h, r⟩ := hj
  have hm := act_centered q g hp
  rw [centered, Finset.mem_filter] at hm
  have hs := ((mem_oneSites q _).mp hm.1).1
  have he := readback_eq hs l h r
  apply (mem_block _ _).mpr
  refine ⟨-g, ?_⟩
  rw [← he, ← act_add, neg_add_cancel, act_zero]

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
