module

public import RFEscapeBlock
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E)

omit [Fintype I] [DecidableEq I] in
theorem proper {u : E} {R J : Finset I} (hu : u ≠ 0)
    (hr : Incident L u R) (hj : J ⊆ R) : ProperRows L J := by
  have hv : u ∈ (rows L J).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    exact fun _ ht => vanishing L hr hj ht
  have hn : Nontrivial (rows L J).dualCoannihilator := by
    refine ⟨⟨⟨u, hv⟩, 0, ?_⟩⟩
    intro h
    exact hu (congrArg Subtype.val h)
  have hpos : 0 < finrank ℂ (rows L J).dualCoannihilator := finrank_pos_iff.mpr hn
  exact (lt_add_of_pos_right _ hpos).trans_eq
    (Subspace.finrank_add_finrank_dualCoannihilator_eq (rows L J))

omit [Fintype I] in
/-- It is enough to minimize one nonempty block. Its connectedness
is a conclusion, and its closure is taken among all original labels. -/
theorem component (hn : ∀ i, L i ≠ 0) {u : E} {R : Finset I}
    (hu : u ≠ 0) (hr : Incident L u R) (hR : R.Nonempty) :
    ∃ J : Finset I, J ⊆ R ∧ J.Nonempty ∧ IsBlock L R J ∧ FlatRows L J ∧
      ProperRows L J ∧ ConnectedRows L J := by
  classical
  let M := fun n : ℕ => ∃ J : Finset I, J ⊆ R ∧ J.Nonempty ∧ IsBlock L R J ∧ J.card = n
  have hm : ∃ n, M n :=
    ⟨R.card, R, fun _ hi => hi, hR,
      ⟨LinearMap.id, fun _ _ => rfl, fun _ hi h => (h hi).elim⟩, rfl⟩
  obtain ⟨J, hJ, hj, hb, hnJ⟩ := Nat.find_spec hm
  refine ⟨J, hJ, hj, hb, block_flat L hn hr hJ hb, proper L hu hr hJ, ?_⟩
  intro K hK hk h
  apply Finset.eq_of_subset_of_card_le hK
  rw [hnJ]
  exact Nat.find_min' hm ⟨K, fun _ hi => hJ (hK hi), hk, descend L hb hK (cut L h), rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
