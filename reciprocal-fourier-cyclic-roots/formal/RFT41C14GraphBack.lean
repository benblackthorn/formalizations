module

public import RFT41C14GraphReceive

public section

/- Both identities hold on the full quotient, not just on closed
   points. The nontrivial signs on graph coordinates are undone. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Physical
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable (q : ℂ)

theorem to_x : toGraph q ∘ Isolate.X q = readTime (l q) :=
  funext fun i => on_slot q (.inl i)

theorem to_z (a : Mark) : toGraph q (inverses q a) = unscale central (r q) a :=
  on_slot q (.inr a)

theorem on_graph :
    (toGraph q).comp (toCarrier q) = AlgHom.id ℂ (G q) := by
  have h := graph_return central_nonzero (Universal.rows (V q) origin central)
  apply Universal.same
  · exact fun c => ((toGraph q).comp (toCarrier q)).commutes c
  · intro a
    change toGraph q (toCarrier q (l q a)) = l q a
    rw [on_l,forms_map,to_x]
    exact congrFun h.1 a
  · intro a
    change toGraph q (toCarrier q (r q a)) = r q a
    rw [on_r,scale,map_smul,to_z]
    exact congrFun h.2 a

theorem on_letters :
    (toCarrier q).comp (toGraph q) = AlgHom.id ℂ (Isolate.Carrier q) := by
  apply Readback.slot_ext (Isolate.relations q)
  intro a
  change toCarrier q (toGraph q (Isolate.slot q a)) = Isolate.slot q a
  rw [on_slot]
  cases a with
  | inl i => exact on_l q (.inl i)
  | inr k =>
    change toCarrier q (unscale central (r q) k) = inverses q k
    rw [unscale,map_smul,on_r]
    exact congrFun (unscale_scale central_nonzero (inverses q)) k

/-- Equivalence of the central graph and the physical inverse-equation algebra. -/
@[expose] def graphEquiv : G q ≃ₐ[ℂ] Isolate.Carrier q :=
  AlgEquiv.ofAlgHom (toCarrier q) (toGraph q) (on_letters q) (on_graph q)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Physical
