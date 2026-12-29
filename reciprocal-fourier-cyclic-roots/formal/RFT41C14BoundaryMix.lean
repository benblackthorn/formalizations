module

public import RFT41C14BoundaryPrime

public section

/- The two zero tests for a given bit layer are the positive wave
   on the sum and difference. A repeated zero tests both parts. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Residues present in at least one parity layer. -/
@[expose] def keys (U : Mask) : Layer := layer U false ∪ layer U true

/-- Sum or difference of the even and odd restrictions. -/
@[expose] def combine (x : Axis) (a : Bool) : Slice :=
  if a then part x false - part x true else part x false + part x true

theorem combined (hq : IsPrimitiveRoot q 14) (x : Axis) (a : Bool) (t : K) :
    read q x (label a t) = image q (combine x a) t := by
  cases a
  · exact (signs hq x t).1
  · exact (signs hq x t).2

theorem zero_image (q : ℂ) (t : K) : image q 0 t = 0 := by
  simp [image]

variable {U V : Mask} {d x : Axis}

theorem Live.part_at (h : Live q U V d x) (b : Bool) (t : K) :
    part d b t ≠ 0 ↔ t ∈ layer U b := (h.rows _).trans (mem_layer U b t).symm

theorem Live.hidden (h : Live q U V d x) (b : Bool) (t : K) (n : t ∉ layer U b) :
    part d b t = 0 :=
  Classical.byContradiction (fun z => n ((h.part_at b t).mp z))

theorem Live.combo_at (h : Live q U V d x) (hq : IsPrimitiveRoot q 14)
    (b : Bool) (t : K) : t ∈ layer U b ↔ image q (combine x b) t = 0 := by
  rw [mem_layer,← combined hq]
  constructor
  · intro m
    exact Classical.byContradiction (fun nz => (h.right _).mp nz m)
  · intro zero
    exact Classical.byContradiction (fun n => (h.right _).mpr n zero)

theorem Live.collapse (h : Live q U V d x) (hq : IsPrimitiveRoot q 14)
    (b : Bool) (size : (keys V).card ≤ (layer U b).card) : combine x b = 0 := by
  refine thin hq (keys V) (layer U b) _ ?_ ?_ size
  · intro t n
    have e := h.flip.hidden false t (fun m => n (Finset.mem_union.mpr (Or.inl m)))
    have o := h.flip.hidden true t (fun m => n (Finset.mem_union.mpr (Or.inr m)))
    cases b <;> simp [combine,e,o]
  · exact fun t ht => (h.combo_at hq b t).mp ht

theorem Live.separate (h : Live q U V d x) (hq : IsPrimitiveRoot q 14)
    (b : Bool) (nz : part d b ≠ 0) : (Both V).card < (layer U b).card := by
  by_contra bad
  apply nz
  refine thin hq (layer U b) (Both V) _ (h.hidden b) ?_ (by omega)
  intro t ht
  have z := (both_zero hq V d h.left t).mp ht
  cases b
  · exact z.1
  · exact z.2

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
