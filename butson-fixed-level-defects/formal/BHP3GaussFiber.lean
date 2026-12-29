module

public import BHP3GaussSelector

public section

/- The actual centered carrier on these two characters, without using
dimension, spectral simplicity, or unitarity of the uncompressed matrix. -/
namespace BHP3Rect.Gauss

variable {K : Type*} [CommRing K]

/-- Centered arrays with one prescribed character under translations. -/
@[expose] def Fiber (χ : Phase K) (ν : Plane) (f : Tape K) : Prop := Active χ ν f ∧ W f

variable {χ : Phase K} {ν : Plane} {f g : Tape K}

variable [IsDomain K]

end BHP3Rect.Gauss
