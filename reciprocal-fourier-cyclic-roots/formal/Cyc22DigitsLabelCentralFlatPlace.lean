module

public import Cyc22DigitsLabelCentralFlatPalette
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (Sides)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem keys_ext {U V : Shore} (h₀ : keys U 0 = keys V 0)
    (h₁ : keys U 1 = keys V 1) : U = V := by
  ext i
  have ht : keys U (c22ActualSiteParity i) = keys V (c22ActualSiteParity i) := by
    rcases parity_cases (c22ActualSiteParity i) with he|he
    · rw [he,h₀]
    · rw [he,h₁]
  have he : c22ActualSiteResidue i ∈ keys U (c22ActualSiteParity i) ↔
      c22ActualSiteResidue i ∈ keys V (c22ActualSiteParity i) := by rw [ht]
  rwa [mem_keys,mem_keys,site_key] at he

/-- Site set placing the first keys on even parity and the second on odd. -/
@[expose] def evenFirst (X Y : Keys) : Shore :=
  Finset.univ.filter fun i => c22ActualSiteResidue i ∈
    (if c22ActualSiteParity i = 0 then X else Y)

theorem first_keys (X Y : Keys) :
    keys (evenFirst X Y) 0 = X ∧ keys (evenFirst X Y) 1 = Y := by
  constructor <;> ext x <;>
    simp only [mem_keys,evenFirst,Finset.mem_filter,Finset.mem_univ,true_and,
      c22ActualSiteAtCRT_parity,c22ActualSiteAtCRT_residue,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      ite_true]

/-- Parity assignment of two sets chosen by a Boolean orientation. -/
@[expose] def place : Bool → Keys → Keys → Shore
  | true, X, Y => evenFirst X Y
  | false, X, Y => evenFirst Y X

theorem place_sides (d : Bool) (X Y : Keys) : Sides (place d X Y) X Y := by
  cases d
  · exact .inr ⟨(first_keys Y X).2,(first_keys Y X).1⟩
  · exact .inl (first_keys X Y)

theorem place_exact {U : Shore} {X Y : Keys} (h : Sides U X Y) :
    ∃ d, place d X Y = U := by
  rcases h with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact ⟨true,keys_ext ((first_keys X Y).1.trans h₀.symm) ((first_keys X Y).2.trans h₁.symm)⟩
  · exact ⟨false,keys_ext ((first_keys Y X).1.trans h₁.symm) ((first_keys Y X).2.trans h₀.symm)⟩

theorem place_unique {d e : Bool} {X Y C D : Keys}
    (h : Y.card < X.card) (k : D.card < C.card) (he : place d X Y = place e C D) :
    d = e ∧ X = C ∧ Y = D := by
  have h₀ := congrArg (fun U => keys U 0) he
  have h₁ := congrArg (fun U => keys U 1) he
  cases d <;> cases e <;>
    simp only [place,(first_keys X Y).1,
      (first_keys X Y).2,(first_keys Y X).1,(first_keys Y X).2,
      (first_keys C D).1,(first_keys C D).2,(first_keys D C).1,(first_keys D C).2] at h₀ h₁
  · exact ⟨rfl,h₁,h₀⟩
  · rw [h₀,h₁] at h
    omega
  · rw [h₀,h₁] at h
    omega
  · exact ⟨rfl,h₀,h₁⟩

theorem place_flip (d : Bool) (X Y : Keys) : (place d X Y)ᶜ = place (!d) Yᶜ Xᶜ := by
  cases d <;> apply keys_ext <;>
    simp only [place,Bool.not_false,Bool.not_true,
      opposite_keys,(first_keys X Y).1,(first_keys X Y).2,(first_keys Y X).1,
      (first_keys Y X).2,(first_keys Yᶜ Xᶜ).1,(first_keys Yᶜ Xᶜ).2,
      (first_keys Xᶜ Yᶜ).1,(first_keys Xᶜ Yᶜ).2]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
