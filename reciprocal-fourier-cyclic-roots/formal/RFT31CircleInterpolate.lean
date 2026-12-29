module

public import RFT31CircleOrder
public import RFT31CircleNorms
public import RFT31CircleStagger

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n] {s r a q : ℕ} {ω t : ℂ}
variable {v x : ZMod n → ℂ} {V X : Chart n}

theorem pair_extension (hr : 2*r < period s) (hv : narrow s r V) (hx : narrow s r X)
    (hs : tested s V X) (ht : t ≠ 0) : mating (atPhase V t) (atPhase X t) := by
  let : NeZero (period s) := ⟨(period_pos s).ne'⟩
  intro h hh
  have paired := add (lag_band hr hv h) (lag_band hr hx h)
  exact interpolates_constant (f := fun z => lag (atPhase V z) h + lag (atPhase X z) h)
    (by omega : r < period s) paired (fun _ hz => hs _ hz h hh) ht

theorem lift_anchors (hr : 2*r < period s) (hv : narrow s r V)
    (hs : ∀ z : ℂ, z ^ period s = 1 → anchors ω (atPhase V z)) (ht : t ≠ 0) :
    anchors ω (atPhase V t) := by
  let : NeZero (period s) := ⟨(period_pos s).ne'⟩
  have he : r < period s := by omega
  exact ⟨interpolates_constant he (value_band hr hv ω 0) (fun _ hz => (hs _ hz).1) ht,
    interpolates_constant he (value_band hr hv ω (middle n)) (fun _ hz => (hs _ hz).2) ht⟩

theorem all_nonzero (ha : n + 1 = 3 ^ a) (hω : IsPrimitiveRoot ω n)
    (hr : 2*r < period s) (hv : narrow s r V) (hx : narrow s r X)
    (hs : tested s V X) : extendsAt ω V X := by
  have hh (z : ℂ) (hz : z ^ period s = 1) :
      anchors ω (atPhase V z) ∧ anchors ω (atPhase X z) :=
    signed_anchors ha hω (phase_order hv hz) (phase_order hx hz) (hs _ hz)
  intro t ht
  exact ⟨pair_extension hr hv hx hs ht, lift_anchors hr hv (fun _ hz => (hh _ hz).1) ht,
    lift_anchors hr hx (fun _ hz => (hh _ hz).2) ht⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
