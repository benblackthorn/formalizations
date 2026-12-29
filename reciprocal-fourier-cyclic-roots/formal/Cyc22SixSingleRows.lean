module

public import Cyc22SixSingleInsert
public import Cyc22SquareKeys

/-! Recover the six rows, the unique shared residue, and the second minority row. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem choose_majority {U : Shore} (hc : U.card = 8) (hm : majority U = 6) :
    ∃ α : Fin 2, (keys U α).card = 6 ∧ (keys U (opposite α)).card = 2 := by
  have h := key_total U
  have hx := (key_majority U).trans hm
  by_cases h₀ : (keys U 0).card = 6
  · refine ⟨0, h₀, ?_⟩
    change (keys U 1).card = 2
    omega
  refine ⟨1, by omega, ?_⟩
  change (keys U 0).card = 2
  omega

private theorem overlap {U : Shore} (α : Fin 2) (hu : doubles U = 1) :
    (keys U α ∩ keys U (opposite α)).card = 1 := by
  have he := (key_inter U).trans hu
  fin_cases α
  · exact he
  rw [Finset.inter_comm]
  exact he

theorem original_rows {U : Shore} (hc : U.card = 8) (hm : majority U = 6)
    (hu : doubles U = 1) :
    ∃ (α : Fin 2) (y k : F), RowsAt U (keys U α) α y k ∧ y+k ∉ keys U α ∧
      keys U (opposite α) = {y,y+k} := by
  obtain ⟨α, hα, hβ⟩ := choose_majority hc hm
  let M := keys U α
  let N := keys U (opposite α)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (overlap α hu)
  have h₀ : y ∈ M ∩ N := by rw [show M ∩ N = {y} from hy]; simp
  obtain ⟨hyM,hyN⟩ := Finset.mem_inter.mp h₀
  have h₁ : (N.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hyN, show N.card = 2 from hβ]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h₁
  have h₂ : v ∈ N.erase y := by rw [hv]; simp
  obtain ⟨hne,hvN⟩ := Finset.mem_erase.mp h₂
  have hvM : v ∉ M := by
    intro h
    have hi : v ∈ M ∩ N := Finset.mem_inter.mpr ⟨h, hvN⟩
    rw [show M ∩ N = {y} from hy] at hi
    exact hne (Finset.mem_singleton.mp hi)
  have hv' : y+(v-y) = v := by ring
  refine ⟨α, y, v-y, ⟨sub_ne_zero.mpr hne, hα, hyM,
    fun _ h => mem_keys.mp h, mem_keys.mp hyN, ?_⟩, ?_, ?_⟩
  · rw [hv']
    exact mem_keys.mp hvN
  · rw [hv']
    exact hvM
  rw [hv']
  exact (Finset.insert_erase hyN).symm.trans (congrArg (insert y) hv)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
