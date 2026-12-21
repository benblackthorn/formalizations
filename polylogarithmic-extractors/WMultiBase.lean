module

public import WalshRank

/-! # Amplification levels and the truncated product estimator -/

public section
noncomputable section
open Classical

namespace WalshRank

namespace Product

/-- Amplification levels from zero through R. -/
abbrev Level (R : ℕ) := Fin (R + 1)

variable {R n : ℕ} {I : Type} [Fintype I]

/-- Level assignments whose sum is at most R. -/
@[expose] def bins (I : Type) [Fintype I] (R : ℕ) : Finset (I → Level R) :=
  Finset.univ.filter fun j => (∑ i, (j i).val) ≤ R

/-- Successive difference of matrix samples, with zero before the first sample. -/
@[expose] def delta (M : Level R → CM n) (j : Level R) : CM n :=
  M j - if h : 0 < j.val then M ⟨j.val - 1, by omega⟩ else 0

/-- Sum of entrywise products of differences within the total level budget. -/
@[expose] def estimate (M : I → Level R → CM n) : CM n :=
  ∑ j ∈ bins I R, Matrix.of fun x y => ∏ i, delta (M i) (j i) x y

/-- One plus the last bad level, or zero if no level is bad. -/
@[expose] def lastFailure (bad : Level R → Prop) : ℕ :=
  Finset.univ.sup (fun j => if bad j then j.val + 1 else 0)

end Product
end WalshRank
