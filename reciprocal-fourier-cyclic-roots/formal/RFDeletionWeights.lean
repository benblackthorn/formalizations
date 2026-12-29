module

public import RFLossConservation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion

open Module Filter Topology Escape Decone Loss

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w m : I → ℂ}

/-- Unbalanced on the original proper connected flats. The forms may
repeat, as they do in the restriction step. -/
abbrev Good (L : I → Dual ℂ E) (w : I → ℂ) : Prop :=
  (∀ i, w i ≠ 0) ∧ (∑ i, w i = 0) ∧ ∀ R, ¬ Active L w R

omit [FiniteDimensional ℂ E] in
theorem hypotheses (hn : ∀ i, L i ≠ 0) (hw : Good L w) : Hypotheses L w :=
  ⟨hn, hw.1, hw.2.1, fun R h => (hw.2.2 R h).elim, fun R h => (hw.2.2 R h).elim⟩

omit [FiniteDimensional ℂ E] in
theorem admissible (hw : Good L w) (hm : ∑ i, m i = 0) : Admissible L w m :=
  ⟨hm, fun R h => (hw.2.2 R h).elim⟩

omit [Fintype I] [DecidableEq I] in
theorem at_zero (w m : I → ℂ) : pencil w m 0 = w := by
  funext i
  rw [pencil, zero_mul, add_zero]

omit [Fintype I] [DecidableEq I] in
theorem shift (w m : I → ℂ) (x y : ℂ) :
    pencil (pencil w m x) m (y - x) = pencil w m y := by
  funext i
  change w i + x * m i + (y - x) * m i = w i + y * m i
  rw [add_assoc, ← add_mul, add_comm x (y - x), sub_add_cancel]

/-- Include the centre: this is local constancy, not only a statement
of equality away from the special parameter. -/
theorem same_near (P : Patch L) (hn : ∀ i, L i ≠ 0) (hw : Good L w)
    (hm : ∑ i, m i = 0) :
    ∀ᶠ ε : ℂ in 𝓝 0,
      finrank ℂ (P.Scheme (pencil w m ε)) = finrank ℂ (P.Scheme w) := by
  let : IsEmpty (Boundary L w) := ⟨fun r => hw.2.2 r.val r.property⟩
  have hc := (conservation P (hypotheses hn hw) m (admissible hw hm)).2
  filter_upwards [eventually_nhdsWithin_iff.mp hc] with ε hε
  by_cases he : ε = 0
  · rw [he, at_zero]
  · rw [(hε he).2, Nat.card_of_isEmpty, add_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion
