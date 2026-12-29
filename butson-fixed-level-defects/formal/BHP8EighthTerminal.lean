module

public import BHP8EighthPrint

import BHP8EighthSupply
import BHP8PanelComplete

public section

/- The only input below is the fully instantiated finite packet. -/
namespace BHP8Eighth

theorem eighth_root_tower : eighthRootTower := by
  apply Readback.printed
  intro q inst h
  exact Readback.supply h Butson.EightMoment.Exact.Packet.exact_input

/-- The dephased share on the same ordinary matrix with one external Fourier factor. -/
theorem marked_clock {q : ℕ} [NeZero q] (h : 8 ∣ q) :
    BHP8.Peak.Share (fun r => firstRank Complex.ofRealHom (attached q r) ((fun _ => 0), 0))
      (fun r => firstRank (Rat.castHom ℂ) (attached q r) ((fun _ => 0), 0)) :=
  (Readback.project (Readback.supply h Butson.EightMoment.Exact.Packet.exact_input)).2.2

end BHP8Eighth
