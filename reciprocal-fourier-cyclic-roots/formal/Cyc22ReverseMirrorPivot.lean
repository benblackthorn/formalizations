module

public import Cyc22ReverseAnnihilator
public import Cyc22IntegralPivot

/-! A left-kernel obstruction does not require reducing complex coefficients. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_out → within_out

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Polynomial IntegralJet

attribute [local instance] primeFact

/-- The columns evaluated at zero have trivial kernel on the specified rows. -/
abbrev Full {n : ℕ} (E : Keys) (P : Fin n → F → ℤ[X]) : Prop :=
  ∀ v : Fin n → F,
    (∀ e ∈ E, (∑ j, atInt (0 : F) (P j e) * v j) = 0) → ∀ i, v i = 0

private theorem attached {n : ℕ} {E : Keys} {w : Signal}
    (hw : Within E w) (τ : Fin n ≃ ↥E) (f : Signal) :
    (∑ i, f (τ i).val * w (τ i).val) = price w f := by
  calc
    _ = ∑ i : ↥E, w i.val * f i.val :=
      Fintype.sum_equiv τ _ _ (fun _ => mul_comm _ _)
    _ = ∑ x ∈ E, w x * f x := Finset.sum_attach E (fun x => w x * f x)
    _ = price w f := by
      unfold price
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [within_out hw hx,zero_mul]

theorem forbids {q : C22ProjectiveRoot} {k : F} {E Y D : Keys} {w : Signal}
    (hw : Weight q k E Y D w) {n : ℕ} (he : E.card = n)
    (P : Fin n → F → ℤ[X]) (h : ∀ j, price w (tagged q (P j)) = 0) :
    ¬ Full E P := by
  intro hv
  let τ : Fin n ≃ ↥E := Fintype.equivOfCardEq (by simp [he])
  let B : Matrix (Fin n) (Fin n) ℤ[X] := Matrix.of fun i j => P j (τ i).val
  have hB : kernelFree ((atInt (0 : F)).mapMatrix B) := by
    intro v hz
    apply hv v
    intro e hE
    obtain ⟨i,hi⟩ := τ.surjective ⟨e,hE⟩
    have u := hz i
    change (∑ j, atInt (0 : F) (P j (τ i).val)*v j) = 0 at u
    rw [hi] at u
    exact u
  let N := (atInt (gap q)).mapMatrix B
  have hd : (Matrix.transpose N).det ≠ 0 := by
    rw [Matrix.det_transpose]
    unfold N
    rw [← RingHom.map_det]
    exact live_lift q B hB
  let v : Fin n → ℂ := fun i => w (τ i).val
  have hn : Matrix.mulVec (Matrix.transpose N) v = 0 := by
    funext j
    exact (attached hw.support τ (tagged q (P j))).trans (h j)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hn
  apply hw.live
  funext x
  by_cases hx : x ∈ E
  · obtain ⟨i,hi⟩ := τ.surjective ⟨x,hx⟩
    have u := congrFun hz i
    change w (τ i).val = 0 at u
    rw [hi] at u
    exact u
  exact within_out hw.support hx

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
