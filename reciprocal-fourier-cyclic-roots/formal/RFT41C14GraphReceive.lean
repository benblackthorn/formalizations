module

public import RFT41C14GraphMatchRows

public section

/- The two arrays in the full graph, and x,y,t recovered at every
   original generator of the smaller polynomial presentation. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Physical
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable (q : ℂ)

/-- Graph quotient at the central signed weights. -/
abbrev G := atlas q central
/-- Universal primal graph readings at the central weights. -/
abbrev l := Universal.x (V q) origin central
/-- Universal weighted dual readings at the central weights. -/
abbrev r := Universal.d (V q) origin central

/-- Recover time coordinates and unweighted inverses in the graph. -/
@[expose] def tuple : Isolate.Slot → G q :=
  Sum.elim (readTime (l q)) (unscale central (r q))

theorem zero_row (k : RF.T41.RootSlots.Row Isolate.keep) :
    Isolate.rows q (tuple q) k = 0 := by
  have h := weighted_of_graph central_nonzero (Universal.rows (V q) origin central)
  exact Isolate.equations.mp ((match_rows q _ _).mp h) k

theorem killed :
    ∀ a ∈ Isolate.relations q, MvPolynomial.aeval (tuple q) a = 0 := by
  let f : Isolate.Polys →ₐ[ℂ] G q := MvPolynomial.aeval (tuple q)
  have le : Isolate.relations q ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change f (Isolate.rows q MvPolynomial.X k) = 0
    have read : f ∘ MvPolynomial.X = tuple q := by
      funext i
      unfold f
      rw [Function.comp_apply,MvPolynomial.aeval_X]
    rw [Isolate.rows_map,read]
    exact zero_row q k
  exact fun _ h => le h

/-- Map from the physical quotient to the central graph quotient. -/
@[expose] def toGraph : Isolate.Carrier q →ₐ[ℂ] G q :=
  Ideal.Quotient.liftₐ (R₁:=ℂ) (Isolate.relations q) (MvPolynomial.aeval (tuple q)) (killed q)

theorem on_slot (i : Isolate.Slot) : toGraph q (Isolate.slot q i) = tuple q i := by
  change MvPolynomial.aeval (tuple q) (MvPolynomial.X i : Isolate.Polys) = _
  rw [MvPolynomial.aeval_X]

/-- Universal inverse attached to a time or frequency label. -/
@[expose] def inverses (a : Mark) : Isolate.Carrier q := Isolate.slot q (.inr a)

theorem weighted : Weighted q central (Isolate.X q) (inverses q) :=
  (match_rows q _ _).mpr (Isolate.universal q)

/-- Evaluation of the graph algebra on the universal physical solution. -/
@[expose] def toCarrier : G q →ₐ[ℂ] Isolate.Carrier q :=
  Universal.lift (graph_of_weighted central_sum (weighted q))

theorem on_l (a : Mark) : toCarrier q (l q a) = forms q (Isolate.X q) a :=
  Universal.lift_x (graph_of_weighted central_sum (weighted q)) a

theorem on_r (a : Mark) : toCarrier q (r q a) = scale central (inverses q) a :=
  Universal.lift_d (graph_of_weighted central_sum (weighted q)) a

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Physical
