module

public import Cyc22OrbitAffineRanks
public import Cyc22OrbitStabilizers

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Number of sites of the mask on the specified parity. -/
@[expose] def c22OrbitWidth (U : Finset (Fin 22)) (p : ZMod 2) : ℕ :=
  (U.filter fun i => c22OrbitParity i = p).card

theorem c22OrbitWidth_move (U : Finset (Fin 22)) (g : C22OrbitMotion) (p t : ZMod 2) :
    c22OrbitWidth (c22OrbitMove g p U) t = c22OrbitWidth U (t - p) := by
  unfold c22OrbitWidth c22OrbitMove
  rw [Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  rw [Finset.mem_filter, Finset.mem_filter]
  change (i ∈ U ∧ c22OrbitParity (c22OrbitMoveSite g p i) = t) ↔ _
  rw [c22OrbitMoveSite_parity, eq_sub_iff_add_eq]

theorem c22OrbitLayer_disjoint (U : Finset (Fin 22))
    (h : c22OrbitWidth U 0 ≠ c22OrbitWidth U 1) :
    Disjoint (c22OrbitLayer U 0) (c22OrbitLayer U 1) := by
  apply Finset.disjoint_left.mpr
  intro W h₀ h₁
  obtain ⟨g, hg⟩ := (c22OrbitLayer_mem U W 0).mp h₀
  obtain ⟨k, hk⟩ := (c22OrbitLayer_mem U W 1).mp h₁
  have e := congrArg (fun S => c22OrbitWidth S 0) (hg.trans hk.symm)
  change c22OrbitWidth (c22OrbitMove g 0 U) 0 = c22OrbitWidth (c22OrbitMove k 1 U) 0 at e
  rw [c22OrbitWidth_move, c22OrbitWidth_move, sub_zero,
    show (0 : ZMod 2) - 1 = 1 from by decide] at e
  exact h e

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
