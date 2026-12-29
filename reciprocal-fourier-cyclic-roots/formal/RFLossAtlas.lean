module

public import RFLossOrdinary
public import RFLossOne

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L) (a : Plan L w)
  (B : Tubes (centres P a)) {m : I → ℂ} (H : Hypotheses L w) (hm : Admissible L w m)

include H hm in
theorem boundary_packet (r : Boundary L w) :
    ∃ T : LocalPacket P a B m (.inr r), Captures P a (.inr r) T.accept := by
  let A := atFlat a r
  obtain ⟨U, hu, hpu, hsub, he⟩ := moving_window A m (B.region (.inr r))
    (B.open_region _) (B.centre_mem (.inr r))
  refine ⟨⟨onChart A U, chart_invariant A U, ?_⟩, ?_⟩
  · refine (he.and away_event).mono ?_
    intro ε hε
    exact branch_account A P (pencil w m ε) (moving_total hm H.total ε)
      (moving_break hm r ε hε.2) (B.region (.inr r)) (B.scalar (.inr r)) U hsub hε.1
  · exact ⟨U, hu.mem_nhds hpu, fun _ _ _ _ h _ => h⟩

include H hm in
theorem packet_exists (t : Tag P w) :
    ∃ T : LocalPacket P a B m t, Captures P a t T.accept := by
  rcases t with p | r
  · exact ordinary_packet P a B H hm p
  · exact boundary_packet P a B H hm r

include H hm in
theorem atlas_exists :
    ∃ T : ∀ t, LocalPacket P a B m t, ∀ t, Captures P a t (T t).accept :=
  ⟨fun t => Classical.choose (packet_exists P a B H hm t),
    fun t => Classical.choose_spec (packet_exists P a B H hm t)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
