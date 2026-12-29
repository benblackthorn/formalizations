module

public import Cyc22ActualCentralResidualCorank

public section

/-! Same-root transpose of the literal rectangular C22 Fourier minor. The two original residual
shores exchange without any relabeling or root change. Only the entry and rank identities are
supplied. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22OrderedFourierMinor_swap (q : C22ProjectiveRoot) (U V : Finset (Fin 22)) :
    c22OrderedFourierMinor q V U = (c22OrderedFourierMinor q U V).transpose := by
  funext v u
  change c22OrderedFourierMinor q V U v u = c22OrderedFourierMinor q U V u v
  calc
    _ = q.val ^ (v.val.val * u.val.val) := c22OrderedFourierMinor_entry q V U v u
    _ = q.val ^ (u.val.val * v.val.val) :=
      congrArg (fun d : ℕ => q.val ^ d) (Nat.mul_comm _ _)
    _ = _ := (c22OrderedFourierMinor_entry q U V u v).symm

theorem c22OrderedFourierMinor_rank_swap (q : C22ProjectiveRoot) (U V : Finset (Fin 22)) :
    (c22OrderedFourierMinor q V U).rank = (c22OrderedFourierMinor q U V).rank := by
  rw [c22OrderedFourierMinor_swap q U V, Matrix.rank_transpose]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
