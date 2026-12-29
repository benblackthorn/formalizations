module

import RFT41LogPresentation
public import RFT41LogZero

public section

/- The input is the ordinary central system after x_0 = 1, including every time and frequency
inverse. No equations are assumed to hold in the raw polynomial ring. -/

namespace CyclicLocalizationFragment.LogChart
noncomputable section

variable {n : ℕ} [NeZero n] {q : ℂ}
variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Backward transform scaled by the reciprocal group order. -/
@[expose] def forcedT (q : ℂ) (y : G n → A) (j : G n) :=
  Labelled.backward q y j * freqScale A n

private theorem forced_unit (hq : IsPrimitiveRoot q n) (x y : G n → A)
    (xy : ∀ i, x i * y i = 1) (z : ∀ k, lags x y k = 0) (j : G n) :
    Labelled.forward q x j * forcedT q y j = 1 := by
  have e := Labelled.hA hq x y xy j
  have d (k : G n) : Labelled.dephase (Labelled.lag x y) k = 0 := z k
  simp only [d,mul_zero,Finset.sum_const_zero,sub_eq_zero] at e
  rw [forcedT,← mul_assoc,e,freqScale_eq]

/-- Every t-slot is now monic linear. Lag zero is dephased, not a
    spurious equation n = 0. The time-unit slots are unchanged. -/
@[expose] def triangle (q : ℂ) (u : Triples n A) : Mark n ⊕ G n → A
  | .inl (.inl i) => X u i * timeInv u i - 1
  | .inl (.inr j) => freqInv u j - forcedT q (timeInv u) j
  | .inr k => lags (X u) (timeInv u) k

theorem triangle_iff (hq : IsPrimitiveRoot q n) (u : Triples n A) :
    solves (central n q) (origin n) u ↔
      X u 0 = 1 ∧ ∀ k, triangle q u k = 0 := by
  rw [signed_iff hq u,open_iff q u]
  constructor
  · rintro ⟨⟨base,xy,st⟩,z⟩
    refine ⟨base,?_⟩
    rintro ((i|j)|k)
    · exact sub_eq_zero.mpr (xy i)
    · exact sub_eq_zero.mpr (inv_unique (st j) (forced_unit hq _ _ xy z j))
    · exact z k
  · rintro ⟨base,h⟩
    have xy (i : G n) : X u i * timeInv u i = 1 :=
      sub_eq_zero.mp (h (.inl (.inl i)))
    have z (k : G n) : lags (X u) (timeInv u) k = 0 := h (.inr k)
    refine ⟨⟨base,xy,?_⟩,z⟩
    intro j
    have t : freqInv u j = forcedT q (timeInv u) j :=
      sub_eq_zero.mp (h (.inl (.inr j)))
    rw [t]
    exact forced_unit hq _ _ xy z j

end
end CyclicLocalizationFragment.LogChart
