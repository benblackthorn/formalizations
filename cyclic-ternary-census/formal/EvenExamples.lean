module

public import FrameFifty
public import FrameFiftySix
public import NativeFibre

public section

namespace AntipodalParity
open TernaryMate

namespace FrameFifty
@[expose] def site (i : ℕ) : Bool × ZMod 50 := (decide (25 ≤ i), ↑(i % 25))
theorem no_lift {u v : W 50} (hu : SameParent u a 25) (hv : SameParent v b 25) :
    ¬ ∀ s : ZMod 50, s≠0 → complexLag u s + complexLag v s = -2 :=
  fibre 25 left right site (by decide) (by decide) no_pair hu hv
end FrameFifty

namespace FrameFiftySix
@[expose] def site (i : ℕ) : Bool × ZMod 56 := (decide (28 ≤ i), ↑(i % 28))
theorem no_lift {u v : W 56} (hu : SameParent u a 28) (hv : SameParent v b 28) :
    ¬ ∀ s : ZMod 56, s≠0 → complexLag u s + complexLag v s = -2 :=
  fibre 28 left right site (by decide) (by decide) no_pair hu hv
end FrameFiftySix

end AntipodalParity
