module

public import RFT31PrintedListedStatement
public import RFT31RosterKey26Statement

public import RFT31RosterKey26Proof
import RFT31PrintedListedConformance
import RFT31NamedRelation
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace RFT31.OriginalTernaryPremises.LiteralRoster

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster (Time Index key)
open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages (Point)
open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine (readerRefl)
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed (fixedRows schemes)
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
  (printed_listed_conforms)

private theorem cubic_lift (ξ : ℂ) (hc : ξ ^ 3 = 1) (hu : ξ ≠ 1) :
    ∃ η : ℂ, IsPrimitiveRoot η 9 ∧ η ^ 3 = ξ := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, IsPrimitiveRoot r 9 :=
    ⟨_, Complex.isPrimitiveRoot_exp 9 (by decide)⟩
  have h9 : ξ ^ 9 = 1 := by
    rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hc, one_pow]
  obtain ⟨k, hk, he⟩ := hr.eq_pow_of_pow_eq_one h9
  have hd : 9 ∣ k * 3 := hr.dvd_of_pow_eq_one (k * 3) (by rw [pow_mul, he, hc])
  have hn : k ≠ 0 := by
    intro h
    subst k
    apply hu
    simpa using he.symm
  obtain ⟨d, hd⟩ := hd
  have hcases : k = 3 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl
  · exact ⟨r, hr, he⟩
  · refine ⟨r ^ 2, (hr.pow_iff_coprime (by decide : 0 < 9) 2).mpr (by decide), ?_⟩
    rw [← pow_mul]
    exact he

private theorem literal26_from_ninth (k : Fin 32) (η : ℂ)
    (hη : IsPrimitiveRoot η 9) :
    let r := roster (keyOrdinal k)
    ∃ hn : r.n = 26,
      let X : Point := fun b j => decoded r (η ^ 3) b (cast (congrArg ZMod hn.symm) j)
      fixedRows X ∧ (k.val ≠ 9 → ∀ ω : ℂ, IsPrimitiveRoot ω 26 → schemes ω X) := by
  obtain ⟨hn, hs⟩ := same_physical_decode k η
  let X : Point := fun b j =>
    decoded (roster (keyOrdinal k)) (η ^ 3) b (cast (congrArg ZMod hn.symm) j)
  let k' : Index := Fin.castAdd 17 k
  let Y : Point :=
    Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.decoded (key k') η
  have hxy : X = Y := by
    funext b j
    exact hs b j
  have hm := printed_listed_conforms.2.1.2.2 k' (key k')
    (readerRefl (key k')) η hη
  refine ⟨hn, ?_⟩
  change fixedRows X ∧ (k.val ≠ 9 → ∀ ω : ℂ, IsPrimitiveRoot ω 26 → schemes ω X)
  rw [hxy]
  refine ⟨hm.1, ?_⟩
  intro hk ω hω
  have hlt : k'.val < 32 := k.isLt
  have hne : k'.val ≠ 9 := hk
  exact hm.2 (Or.inl ⟨hlt, hne⟩) ω hω

/-- The literal order-26 physical rows named by the 32 original reader keys.
The unrestricted torsion-mate conclusions hold for every key; the full reciprocal
fibre conclusion additionally holds for every key other than the original key 9. -/
theorem literal26_original_shores (k : Fin 32) (ξ : ℂ)
    (hc : ξ ^ 3 = 1) (hu : ξ ≠ 1) :
    let r := roster (keyOrdinal k)
    ∃ hn : r.n = 26,
      let X : Point := fun b j => decoded r ξ b (cast (congrArg ZMod hn.symm) j)
      fixedRows X ∧ (k.val ≠ 9 → ∀ ω : ℂ, IsPrimitiveRoot ω 26 → schemes ω X) := by
  obtain ⟨η, hη, hcube⟩ := cubic_lift ξ hc hu
  rw [← hcube]
  exact literal26_from_ninth k η hη

end RFT31.OriginalTernaryPremises.LiteralRoster
