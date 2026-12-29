module

public import Cyc22DigitsLabelCentralFlatJetDuoLow

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming root_product_zero → zero_root

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- The actual positive singletons, not the whole positive
parity layer. -/
abbrev positiveKeys (u v h k : F) (N : Keys) :=
  (insert u (insert v (insert h (insert k N))))ᶜ

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming rootProduct → rootOf

theorem pos_key {x : F} :
    x ∈ positiveKeys u v h k N ↔ x ≠ u ∧ x ≠ v ∧ x ≠ h ∧ x ≠ k ∧ x ∉ N := by
  simp only [positiveKeys,Finset.mem_compl,Finset.mem_insert,not_or]

theorem Duo.four (m : Duo u v h k N) (hc : N.card = 3) :
    (positiveKeys u v h k N).card = 4 := by
  rw [positiveKeys,Finset.card_compl,ZMod.card,
    Finset.card_insert_of_notMem (show u ∉ insert v (insert h (insert k N)) by
      simp [m.uv,m.uh,m.uk,m.un]),
    Finset.card_insert_of_notMem (show v ∉ insert h (insert k N) by
      simp [m.vh,m.vk,m.vn]),
    Finset.card_insert_of_notMem (show h ∉ insert k N by simp [m.hk,m.hn]),
    Finset.card_insert_of_notMem m.kn,hc]

theorem joined_support {x : F} (hn : x ∉ N) :
    fourRoot u v h k x * rootOf (positiveKeys u v h k N) x = 0 := by
  by_cases hu : x = u
  · simp [fourRoot,hu]
  by_cases hv : x = v
  · simp [fourRoot,hv]
  by_cases hh : x = h
  · simp [fourRoot,hh]
  by_cases hk : x = k
  · simp [fourRoot,hk]
  rw [zero_root (pos_key.mpr ⟨hu,hv,hh,hk,hn⟩),mul_zero]

theorem four_labels {P : Keys} (hp : P.card = 4) :
    ∃ a b c d : F, a ∉ ({b,c,d} : Keys) ∧ b ∉ ({c,d} : Keys) ∧ c ≠ d ∧
      P = {a,b,c,d} := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hs : (P.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha,hp]
  obtain ⟨b,c,d,hb,hc,hd,e⟩ := Finset.card_eq_three.mp hs
  exact ⟨a,b,c,d,by rw [← e]; simp,by simp [hb,hc],hd,
    by rw [← e,Finset.insert_erase ha]⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
