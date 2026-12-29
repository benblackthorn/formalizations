module

public import Cyc22EraseSquareEleven

public section

open scoped BigOperators

/- W11 at the original positive q. The two counts are inputs, not
   outputs of the lower bound or of a numerical difference. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical
open Cyc22.Rect.Grading.Regular

attribute [local irreducible] roster

variable {q : ℂ}

/-- Admissible pairs of eleven-element sets with Fourier submatrix of rank ten. -/
@[expose] def rankTen (q : ℂ) : Finset (Finset G × Finset G) :=
  Finset.univ.filter fun p =>
    p.1.card = 11 ∧ p.2.card = 11 ∧ Cyc22.Rect.Grading.fitsBoth p ∧
      (subFourier q p.1 p.2).rank = 10

theorem eleven_iff (hq : IsPrimitiveRoot q 22) (A V : Finset G) :
    (A,V) ∈ losses q 11 ↔ A.card = 11 ∧ V.card = 11 ∧
      Cyc22.Rect.Grading.fitsBoth (A,V) ∧ (subFourier q A V).rank = 10 := by
  rw [loss_iff]
  constructor
  · rintro ⟨ca,cv,fit,low⟩
    have high := fitting_eleven (A := A) (V := V) hq ca cv fit
    change (subFourier q A V).rank < 11 at low
    exact ⟨ca,cv,fit,le_antisymm (Nat.le_of_lt_succ low) high⟩
  · rintro ⟨ca,cv,fit,ten⟩
    exact ⟨ca,cv,fit,lt_of_le_of_lt ten.le (by decide : 10 < 11)⟩

theorem ten_address (hq : IsPrimitiveRoot q 22) :
    rankTen q = losses q 11 := by
  apply Finset.ext
  rintro ⟨A,V⟩
  simp only [rankTen,Finset.mem_filter,eleven_iff hq,Finset.mem_univ,true_and]

attribute [local irreducible] rankTen

theorem ten_moves (hq : IsPrimitiveRoot q 22) (A V : Finset G)
    (ten : (A,V) ∈ rankTen q) :
    (Vᶜ,freqZeros A) ∈ roster q ↔ Moves q A V := by
  rw [ten_address hq,eleven_iff hq] at ten
  obtain ⟨ca,cv,_,rk⟩ := ten
  rw [member,live_iff hq,Neighbours,compl_compl]
  exact ⟨fun h => h.2.2.2,fun h => ⟨(size_eleven cv).1,ca,rk,h⟩⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
