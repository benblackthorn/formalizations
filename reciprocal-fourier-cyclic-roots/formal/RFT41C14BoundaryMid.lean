module

public import RFT41C14BoundaryOrientation

public section

/- The lower shell is impossible. At the midpoint the larger of
   the two majorities may be taken on the first side by transpose. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Parity with more positions, choosing odd in a tie. -/
@[expose] def major (U : Mask) : Bool :=
  if (layer U false).card ≤ (layer U true).card then true else false

/-- Cardinality of the larger parity layer. -/
abbrev big (U : Mask) := (layer U (major U)).card
/-- Cardinality of the smaller parity layer. -/
abbrev few (U : Mask) := (layer U (!(major U))).card

theorem ordered (U : Mask) : few U ≤ big U := by
  by_cases c : (layer U false).card ≤ (layer U true).card
  · simp [few,big,major,c]
  · have h : (layer U true).card ≤ (layer U false).card := by omega
    simpa [few,big,major,c] using h

theorem sum_sizes (U : Mask) : big U + few U = U.card := by
  have h := card_layers U
  unfold big few
  cases major U
  · exact h.symm
  · exact (Nat.add_comm _ _).trans h.symm

variable {U V : Mask} {d x : Axis}

theorem Frame.not_six (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (six : U.card = 6) : False := by
  have z := h.shape6 hq six (major U)
  have y := h.shape6 hq six (!(major V))
  have long : big U ≤ 4 := z.2.1
  have short : 3 ≤ few V := y.2.2.1
  have u := ordered U
  have v := ordered V
  have a := sum_sizes U
  have b := sum_sizes V
  have t := h.total
  have bnd : big U ≤ big V := by omega
  have snd : few U ≤ few V := by omega
  exact h.mismatch hq _ _ u bnd snd

theorem Frame.midpoint (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14) :
    U.card = 7 ∧ V.card = 7 := by
  have u := h.low hq
  have v := h.flip.low hq
  have a : U.card ≠ 6 := h.not_six hq
  have b : V.card ≠ 6 := h.flip.not_six hq
  have t := h.total
  omega

theorem Frame.unequal (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14) :
    few U ≠ few V := by
  intro eq
  have m := h.midpoint hq
  have a := sum_sizes U
  have b := sum_sizes V
  have bigs : big U ≤ big V := by omega
  exact h.mismatch hq _ _ (ordered U) bigs eq.le

theorem Frame.last (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (lt : few U < few V) :
    (few U = 1 ∧ 2 ≤ few V ∧ few V ≤ 3 ∧ (Both V).card = 0) ∨
    (few U = 2 ∧ few V = 3 ∧ (Both V).card ≤ 1) := by
  have m := h.midpoint hq
  have a := sum_sizes V
  have b := ordered V
  have hit : (Both V).card < few U := h.bound hq _
  omega

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
