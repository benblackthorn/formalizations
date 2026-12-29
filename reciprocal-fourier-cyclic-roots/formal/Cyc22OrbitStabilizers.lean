module

public import Cyc22OrbitAffineSites
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators

/-- Left composition on the affine group of residue words, without any
parity quotient. An explicit permutation controls every stabilizer fibre. -/
@[expose] def c22OrbitLeft (g : C22OrbitMotion) : Equiv.Perm C22OrbitMotion where
  toFun h := (g.1 * h.1, (g.1 : ZMod 11) * h.2 + g.2)
  invFun h := (g.1⁻¹ * h.1, (↑(g.1⁻¹) : ZMod 11) * (h.2 - g.2))
  left_inv h := by
    apply Prod.ext
    · change g.1⁻¹ * (g.1 * h.1) = h.1
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    · change (↑(g.1⁻¹) : ZMod 11) * ((g.1 : ZMod 11) * h.2 + g.2 - g.2) = h.2
      rw [add_sub_cancel_right, Units.inv_mul_cancel_left]
  right_inv h := by
    apply Prod.ext
    · change g.1 * (g.1⁻¹ * h.1) = h.1
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    · change (g.1 : ZMod 11) * ((↑(g.1⁻¹) : ZMod 11) * (h.2 - g.2)) + g.2 = h.2
      rw [Units.mul_inv_cancel_left, sub_add_cancel]

theorem c22OrbitMove_comp (g h : C22OrbitMotion) (p t : ZMod 2)
    (U : Finset (Fin 22)) :
    c22OrbitMove g p (c22OrbitMove h t U) = c22OrbitMove (c22OrbitLeft g h) (t+p) U := by
  have he : (c22OrbitEmbed h t).trans (c22OrbitEmbed g p) =
      c22OrbitEmbed (c22OrbitLeft g h) (t+p) := by
    apply Function.Embedding.ext
    intro i
    change c22OrbitMoveSite g p (c22OrbitMoveSite h t i) =
      c22OrbitMoveSite (c22OrbitLeft g h) (t+p) i
    apply c22OrbitSite_ext
    · rw [c22OrbitMoveSite_residue, c22OrbitMoveSite_residue, c22OrbitMoveSite_residue]
      change (g.1 : ZMod 11) * ((h.1 : ZMod 11) * c22OrbitResidue i + h.2) + g.2 =
        (↑(g.1 * h.1) : ZMod 11) * c22OrbitResidue i + ((g.1 : ZMod 11) * h.2 + g.2)
      rw [Units.val_mul, mul_add, mul_assoc, add_assoc]
    · rw [c22OrbitMoveSite_parity, c22OrbitMoveSite_parity, c22OrbitMoveSite_parity,
        add_assoc]
  unfold c22OrbitMove
  rw [Finset.map_map, he]

theorem c22OrbitMove_id (U : Finset (Fin 22)) :
    c22OrbitMove (1,0) 0 U = U := by
  have he : c22OrbitEmbed (1,0) 0 = Function.Embedding.refl (Fin 22) := by
    apply Function.Embedding.ext
    intro i
    change c22OrbitMoveSite (1,0) 0 i = i
    apply c22OrbitSite_ext
    · rw [c22OrbitMoveSite_residue]
      exact (add_zero _).trans (one_mul _)
    · rw [c22OrbitMoveSite_parity, add_zero]
  unfold c22OrbitMove
  rw [he, Finset.map_refl]

theorem c22OrbitMotion_card : Fintype.card C22OrbitMotion = 110 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [Fintype.card_prod, Fintype.card_units, ZMod.card]

/-- Images of a mask under the motions in one parity layer. -/
@[expose] def c22OrbitLayer (U : Finset (Fin 22)) (p : ZMod 2) :
    Finset (Finset (Fin 22)) :=
  Finset.univ.image fun g : C22OrbitMotion => c22OrbitMove g p U

/-- Motions taking one prescribed mask to another with the given parity. -/
@[expose] def c22OrbitFibre (U W : Finset (Fin 22)) (p : ZMod 2) :
    Finset C22OrbitMotion :=
  Finset.univ.filter fun g : C22OrbitMotion => c22OrbitMove g p U = W

/-- Parity-preserving motions fixing the mask. -/
@[expose] def c22OrbitStabilizer (U : Finset (Fin 22)) : Finset C22OrbitMotion :=
  c22OrbitFibre U U 0

theorem c22OrbitLayer_mem (U W : Finset (Fin 22)) (p : ZMod 2) :
    W ∈ c22OrbitLayer U p ↔ ∃ g : C22OrbitMotion, c22OrbitMove g p U = W := by
  simp only [c22OrbitLayer, Finset.mem_image, Finset.mem_univ, true_and]

theorem c22OrbitStabilizer_pos (U : Finset (Fin 22)) :
    0 < (c22OrbitStabilizer U).card :=
  Finset.card_pos.mpr ⟨(1,0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, c22OrbitMove_id U⟩⟩

theorem c22OrbitFibre_card (U W : Finset (Fin 22)) (p : ZMod 2) (h : W ∈ c22OrbitLayer U p) :
    (c22OrbitFibre U W p).card = (c22OrbitStabilizer U).card := by
  obtain ⟨g, rfl⟩ := (c22OrbitLayer_mem U W p).mp h
  symm
  apply Finset.card_equiv (c22OrbitLeft g)
  intro t
  have ht := c22OrbitMove_comp g t p 0 U
  rw [zero_add] at ht
  simp only [c22OrbitStabilizer, c22OrbitFibre, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← ht]
  exact (c22OrbitMove_injective g p).eq_iff.symm

theorem c22OrbitLayer_mul_stabilizer (U : Finset (Fin 22)) (p : ZMod 2) :
    (c22OrbitLayer U p).card * (c22OrbitStabilizer U).card = 110 := by
  calc
    _ = ∑ W ∈ c22OrbitLayer U p, (c22OrbitFibre U W p).card :=
      (Finset.sum_const_nat fun W hW => c22OrbitFibre_card U W p hW).symm
    _ = (Finset.univ : Finset C22OrbitMotion).card :=
      (Finset.card_eq_sum_card_image (fun g : C22OrbitMotion => c22OrbitMove g p U)
        Finset.univ).symm
    _ = 110 := by rw [Finset.card_univ, c22OrbitMotion_card]

theorem c22OrbitLayer_card (U : Finset (Fin 22)) (p : ZMod 2) :
    (c22OrbitLayer U p).card = 110 / (c22OrbitStabilizer U).card := by
  rw [← c22OrbitLayer_mul_stabilizer U p, Nat.mul_div_cancel _ (c22OrbitStabilizer_pos U)]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
