module

public import Cyc22PaleyFourTranspose
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Row and column parameters with a choice of transposition. -/
abbrev FourTag := FourRow × FourCol × Bool

/-- Encoded four-position mask pair in the chosen order. -/
@[expose] def fourCode (t : FourTag) : Masks :=
  match t.2.2 with
  | false => (fourRow t.1,fourCol t.2.1)
  | true => (fourCol t.2.1,fourRow t.1)

theorem four_row_col_ne (r : FourRow) (s : FourCol) : fourRow r ≠ fourCol s := by
  intro e
  have h := (four_row_stats r).2.1
  rw [e,(four_col_stats s).2.1] at h
  exact (by decide : (2 : ℕ) ≠ 3) h

theorem four_code_injective : Function.Injective fourCode := by
  rintro ⟨r,s,b⟩ ⟨u,v,c⟩ e
  cases b <;> cases c <;> simp only [fourCode,Prod.mk.injEq] at e
  · exact Prod.ext (four_row_injective e.1) (Prod.ext (four_col_injective e.2) rfl)
  · exact (four_row_col_ne r v e.1).elim
  · exact (four_row_col_ne u s e.1.symm).elim
  · exact Prod.ext (four_row_injective e.2) (Prod.ext (four_col_injective e.1) rfl)

theorem four_code_positive (q : C22ProjectiveRoot) (t : FourTag) :
    fourCode t ∈ positiveSites q 4 4 := by
  rcases t with ⟨r,s,b⟩
  cases b
  · exact four_codes_positive q r s
  · exact four_flip_sites (four_codes_positive q r s)

theorem four_decode {q : C22ProjectiveRoot} {p : Masks} (hp : p ∈ positiveSites q 4 4) :
    ∃ t, fourCode t = p := by
  rcases p with ⟨U,V⟩
  rcases four_exhaust hp with ⟨hu,hv⟩|⟨hv,hu⟩
  · unfold fourRows at hu
    unfold fourCols at hv
    obtain ⟨r,_,er⟩ := Finset.mem_image.mp hu
    obtain ⟨s,_,es⟩ := Finset.mem_image.mp hv
    exact ⟨(r,s,false),Prod.ext er es⟩
  · unfold fourRows at hv
    unfold fourCols at hu
    obtain ⟨r,_,er⟩ := Finset.mem_image.mp hv
    obtain ⟨s,_,es⟩ := Finset.mem_image.mp hu
    exact ⟨(r,s,true),Prod.ext es er⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
