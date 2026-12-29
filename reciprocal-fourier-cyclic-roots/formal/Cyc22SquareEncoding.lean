module

public import Cyc22SquareKeys
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- The unique literal shore having the given even and odd keys. -/
@[expose] def pack (X Y : Keys) : Shore :=
  Finset.univ.filter fun i =>
    (c22ActualSiteParity i = 0 ∧ c22ActualSiteResidue i ∈ X) ∨
    (c22ActualSiteParity i = 1 ∧ c22ActualSiteResidue i ∈ Y)

theorem pack_even (X Y : Keys) : keys (pack X Y) 0 = X := by
  apply Finset.ext
  intro r
  rw [mem_keys,pack,Finset.mem_filter,c22ActualSiteAtCRT_parity,c22ActualSiteAtCRT_residue]
  simp

theorem pack_odd (X Y : Keys) : keys (pack X Y) 1 = Y := by
  apply Finset.ext
  intro r
  rw [mem_keys,pack,Finset.mem_filter,c22ActualSiteAtCRT_parity,c22ActualSiteAtCRT_residue]
  simp

theorem pack_keys (U : Shore) : pack (keys U 0) (keys U 1) = U := by
  apply Finset.ext
  intro i
  simp only [pack,Finset.mem_filter,Finset.mem_univ,true_and,mem_keys]
  have h := site_key i
  rcases parity_cases (c22ActualSiteParity i) with h₀ | h₁
  · rw [h₀] at h ⊢
    simp [h]
  · rw [h₁] at h ⊢
    simp [h]

theorem pack_size (X Y : Keys) : (pack X Y).card = X.card + Y.card := by
  rw [← key_total,pack_even,pack_odd]

theorem key_bound (C : Keys) : C.card ≤ 11 := by
  simpa only [ZMod.card] using C.card_le_univ

theorem key_compl (C : Keys) : (Cᶜ).card = 11-C.card := by
  rw [Finset.card_compl,ZMod.card]

/-- Host set representing the disjoint union of a free copy of
the eleven sites with a restricted copy C. -/
@[expose] def host (C : Keys) : Shore := pack Finset.univ C

theorem host_card (C : Keys) : (host C).card = 11+C.card := by
  rw [host,pack_size,Finset.card_univ,ZMod.card]

theorem sub_host {U : Shore} {C : Keys} : U ⊆ host C ↔ keys U 1 ⊆ C := by
  constructor
  · intro h r hr
    have h₁ : r ∈ keys (host C) 1 := mem_keys.mpr (h (mem_keys.mp hr))
    rw [host,pack_odd] at h₁
    exact h₁
  · intro h i hi
    simp only [host,pack,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases parity_cases (c22ActualSiteParity i) with h₀ | h₁
    · exact Or.inl ⟨h₀,trivial⟩
    · have hk := site_key i
      rw [h₁] at hk
      exact Or.inr ⟨h₁,h (mem_keys.mpr (by rw [hk]; exact hi))⟩

/-- Switch parity labels on the input shore, keeping all residue keys. -/
@[expose] def exchangeRows (p : Masks) : Masks :=
  (pack (keys p.1 1) (keys p.1 0),p.2)

theorem exchangeRows_involutive : Function.Involutive exchangeRows := by
  intro p
  simp only [exchangeRows,pack_even,pack_odd,pack_keys]

theorem exchangeRows_size (p : Masks) : (exchangeRows p).1.card = p.1.card := by
  change (pack (keys p.1 1) (keys p.1 0)).card = _
  rw [pack_size,Nat.add_comm,key_total]

/-- Keep the actual even column labels fixed. -/
def fibre (C : Keys) : Finset Masks :=
  Finset.univ.filter fun p => keys p.2 0 = C

theorem mem_fibre {C : Keys} {p : Masks} :
    p ∈ fibre C ↔ keys p.2 0 = C := by
  simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
