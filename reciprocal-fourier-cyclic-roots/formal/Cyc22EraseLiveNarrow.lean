module

import Cyc22EraseLiveLabels
public import Cyc22EraseLiveBridge
public import Cyc22EraseFlatExclude
public import Cyc22EraseLivePivotal

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo

variable {q : ℂ}

theorem tested (hq : IsPrimitiveRoot q 22) (A V : Finset G)
    (n : LiveBridge.Narrow q A V) (short : Split.width V = 2) :
    LiveBridge.Test q A V := by
  rcases (labels hq n short).2.2 with ⟨_,miss⟩ | ⟨_,hit⟩
  · exact (reject_empty hq Flat.impossible short miss).elim
  · exact (LiveBridge.tested hq (live n)).mpr (pivotal hq short hit)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
