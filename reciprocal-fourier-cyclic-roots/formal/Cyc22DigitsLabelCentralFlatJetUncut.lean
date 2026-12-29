module

public import Cyc22DigitsLabelCentralFlatJetAllSigns
public import Cyc22DigitsLabelCentralFlatUnrule

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v d x z : F} {N : Keys}

theorem cut_key (h : x ≠ z) (a : F) :
    a ∈ cutSet x z ↔ a ≠ z ∧ (a-x)^5 = (z-x)^5 := by
  have he := palette_mem.mp (cut_mark h)
  rw [cutSet,Finset.mem_erase,fullSet,palette_mem,he]

theorem cut_move (u : F) (hd : d ≠ 0) (h : x ≠ z) :
    changeKeys u d (cutSet x z) = cutSet (changeKey u d x) (changeKey u d z) := by
  have hi := change_inj u hd
  have he (r : F) : changeKey u d r - changeKey u d x = d*(r-x) := by
    unfold changeKey
    ring
  ext a
  obtain ⟨r,rfl⟩ := (changeEquiv u hd).surjective a
  change changeKey u d r ∈ changeKeys u d (cutSet x z) ↔
    changeKey u d r ∈ cutSet (changeKey u d x) (changeKey u d z)
  have ht : changeKey u d x ≠ changeKey u d z := fun e => h (hi e)
  rw [change_mem u hd,cut_key h,cut_key ht,he,he,mul_pow,mul_pow]
  constructor
  · rintro ⟨hr,hrz⟩
    exact ⟨fun e => hr (hi e),congrArg (fun w => d^5*w) hrz⟩
  rintro ⟨hr,hrz⟩
  exact ⟨fun e => hr (congrArg (changeKey u d) e),mul_left_cancel₀ (pow_ne_zero 5 hd) hrz⟩

/-- The earlier two-row convention put the hole first.
Here the double must go to 0 and the hole to 1. -/
theorem reverse_restore (h : u ≠ v) (N : Keys) :
    changeKeys u (v-u) (chart v u N) = N :=
  restore_chart h.symm N

theorem reverse_cut (h : u ≠ v) (he : chart v u N = cutSet 0 1 ∨ chart v u N = cutSet 1 0) :
    N = cutSet u v ∨ N = cutSet v u := by
  have hd := sub_ne_zero.mpr h.symm
  have ha : changeKey u (v-u) 0 = u := by simp [changeKey]
  have hb : changeKey u (v-u) 1 = v := by unfold changeKey; ring
  have hc := reverse_restore h N
  rcases he with he|he
  · rw [he,cut_move u hd zero_ne_one,ha,hb] at hc
    exact Or.inl hc.symm
  rw [he,cut_move u hd one_ne_zero,hb,ha] at hc
  exact Or.inr hc.symm

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
