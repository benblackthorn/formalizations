module

public import FrameFifty
public import FrameFiftySix
public import NativeFibre

public section

namespace AntipodalParity
open TernaryMate

namespace FrameFifty
/-- Index a site by its half and its position modulo 25. -/
@[expose] def site (i : ℕ) : Bool × ZMod 50 := (decide (25 ≤ i), ↑(i % 25))
theorem no_lift {u v : Census.Word 50} (hu : Census.sameColumns u a 25)
    (hv : Census.sameColumns v b 25) :
    ¬ ∀ s : ZMod 50, s≠0 → Census.lag u s + Census.lag v s = -2 :=
  fibre 25 left right site (by decide) (by decide) no_pair hu hv
end FrameFifty

namespace FrameFiftySix
/-- Index a site by its half and its position modulo 28. -/
@[expose] def site (i : ℕ) : Bool × ZMod 56 := (decide (28 ≤ i), ↑(i % 28))
theorem no_lift {u v : Census.Word 56} (hu : Census.sameColumns u a 28)
    (hv : Census.sameColumns v b 28) :
    ¬ ∀ s : ZMod 56, s≠0 → Census.lag u s + Census.lag v s = -2 :=
  fibre 28 left right site (by decide) (by decide) no_pair hu hv
end FrameFiftySix

end AntipodalParity
