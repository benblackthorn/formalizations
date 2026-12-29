module

public import RFT41C14BoundaryPair

public section

/- Every selected row and column is nonzero in its kernel vector;
   every outside test must be nonzero too. The latter two conditions
   are independent of singularity. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Fourier matrix on the specified masks. -/
@[expose] def square (q : ℂ) (U V : Mask) : Matrix ↥U ↥V ℂ :=
  Matrix.of fun i j => phase q i.val j.val

variable {U V : Mask} {d x : Axis}

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
