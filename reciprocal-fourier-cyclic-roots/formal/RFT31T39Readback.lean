module

public import RFT31T39Graphs
public import RFT31NinthRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph

open CyclicFibre NinthFibre RigidTrace
open CongruenceTorus (profile connected torsion)
open CongruenceTorus.Indexed (mateFibre fixedOrder controlled opposite)

variable {ξ ω : ℂ} {x y : Pair}

theorem readback (w : Word) (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    (k : Time) : profile ω (row w ξ) k = energy w ξ ω k := by
  rw [CongruenceTorus.Indexed.reciprocal hω (row_torsion w hξ)]
  exact row_profile w hξ hω k

theorem ninth_order (w : Word) (hξ : IsPrimitiveRoot ξ 9) :
    fixedOrder (row w ξ) 9 := by
  refine ⟨by decide, ?_⟩
  intro j
  rw [row, ← pow_mul, Nat.mul_comm, pow_mul, hξ.pow_eq_one, one_pow]

theorem on_ninth (hv : validAtRoots x) (hs : twoValues x) : ninthAt x := by
  refine ⟨hv, hs, ?_⟩
  intro b ξ ω hξ hω
  have hc := roots_mem ξ ω
  have hu : ∀ j, row (x b) ξ j ∈ colors ξ ω :=
    fun j => (colors ξ ω).pow_mem hc.1 _
  have hg := hs b ξ ω hξ hω
  refine attach hω hc.2 hu (row_zero _ _) (ninth_order _ hξ) (original_mate hv b hξ) ?_ ?_
  · exact (readback _ hξ hω 0).trans hg.1
  · exact (readback _ hξ hω 13).trans hg.2

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph
