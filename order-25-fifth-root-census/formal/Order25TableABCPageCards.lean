module

public import Order25TablePageOrbit
import Mathlib.Algebra.Field.ZMod

/-! Compute the sizes of the ordinary stabilizer orbits for the six representatives in Table 2.
-/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale renaming
  Triple → Coeff

open LegendrePairs.Order25.FifthCensus.SparseCoefficientOrbit (CoeffOrbit movedCoeffs)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private theorem fifth_unit_pow (z : F) (hz : z ≠ 0) : z ^ 4 = 1 :=
  (show ∀ z : F, z ≠ 0 → z ^ 4 = 1 by decide) z hz

private theorem oneCubic_hit (a b : F) (hb : b ≠ 0) :
    ∃ (u v : Fˣ) (x y : F), movedCoeffs u v x y (0,1,0) = (a,b,0) := by
  let U : F := b^3
  have hu : U ≠ 0 := pow_ne_zero _ hb
  have hd : 3 * U^2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hu)
  have ha : U^2 * (3 * (a / (3 * U^2))) = a := by
    calc
      _ = (a / (3 * U^2)) * (3 * U^2) := by ring
      _ = a := div_mul_cancel₀ _ hd
  have hB : U^3 = b := by
    calc
      _ = (b^4)^2 * b := by dsimp [U]; ring
      _ = b := by simp [fifth_unit_pow b hb]
  refine ⟨Units.mk0 U hu,1,a / (3 * U^2),0,?_⟩
  change (U^2 * 1^2 * (0 + 3*1*(a / (3 * U^2)) + 3*0*0),
          U^3 * 1^2 * 1,U^2 * 1^3 * 0) = (a,b,0)
  simpa only [one_pow,mul_one,mul_zero,zero_add,add_zero] using
    (show (U^2 * (3 * (a / (3 * U^2))),U^3,(0 : F)) = (a,b,0) from
      Prod.ext ha (Prod.ext hB rfl))

private theorem oneCubic_shape (q : CoeffOrbit (0,1,0)) :
    q.val.2.1 ≠ 0 ∧ q.val.2.2 = 0 := by
  obtain ⟨u,v,x,y,e⟩ := q.property
  have eb := congrArg (fun p : Coeff => p.2.1) e
  have ec := congrArg (fun p : Coeff => p.2.2) e
  change (u : F)^3 * (v : F)^2 * 1 = q.val.2.1 at eb
  change (u : F)^2 * (v : F)^3 * 0 = q.val.2.2 at ec
  constructor
  · rw [← eb,mul_one]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero u)) (pow_ne_zero _ (Units.ne_zero v))
  · exact ec.symm.trans (mul_zero _)

private def oneCubicEquiv : CoeffOrbit (0,1,0) ≃ F × Fˣ where
  toFun q := ⟨q.val.1,Units.mk0 q.val.2.1 (oneCubic_shape q).1⟩
  invFun p := ⟨(p.1,p.2.val,0),oneCubic_hit p.1 p.2.val (Units.ne_zero p.2)⟩
  left_inv q := Subtype.ext (Prod.ext rfl (Prod.ext rfl (oneCubic_shape q).2.symm))
  right_inv _ := Prod.ext rfl (Units.ext rfl)

theorem one_cubic_coeff_orbit_card : Nat.card (CoeffOrbit (0,1,0)) = 20 := by
  have hF : Nat.card F = 5 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hU : Nat.card Fˣ = 4 := by rw [Nat.card_units, hF]
  simp only [Nat.card_congr oneCubicEquiv,Nat.card_prod,hF,hU]

private theorem pure_square (z : F) (hz : z ≠ 0) : z^2 = 1 ∨ z^2 = 4 :=
  (show ∀ z : F, z ≠ 0 → z^2 = 1 ∨ z^2 = 4 by decide) z hz

private theorem pure_shape (a : F) (q : CoeffOrbit (a,0,0)) :
    q.val = (a,0,0) ∨ q.val = (4*a,0,0) := by
  obtain ⟨u,v,x,y,e⟩ := q.property
  have nz : (u : F)*(v : F) ≠ 0 :=
    mul_ne_zero (Units.ne_zero u) (Units.ne_zero v)
  have scale : (u : F)^2*(v : F)^2 = ((u : F)*(v : F))^2 := by ring
  change ((u : F)^2*(v : F)^2*(a+3*0*x+3*0*y),
    (u : F)^3*(v : F)^2*0,(u : F)^2*(v : F)^3*0) = q.val at e
  simp only [mul_zero,zero_mul,add_zero] at e
  rw [scale] at e
  rcases pure_square _ nz with h | h
  · rw [h,one_mul] at e
    exact Or.inl e.symm
  · rw [h] at e
    exact Or.inr e.symm

private def pureId (a : F) : CoeffOrbit (a,0,0) :=
  ⟨(a,0,0),1,1,0,0,by simp [movedCoeffs]⟩

private def pureFour (a : F) : CoeffOrbit (a,0,0) :=
  ⟨(4*a,0,0),Units.mk0 (2 : F) (by decide),1,0,0,by
    change ((2 : F)^2*1^2*(a+3*0*0+3*0*0),2^3*1^2*0,2^2*1^3*0) = (4*a,0,0)
    simp only [one_pow,mul_one,mul_zero,add_zero,
      show (2 : F)^2 = 4 by decide]⟩

private def pureZeroEquiv : CoeffOrbit (0,0,0) ≃ Unit where
  toFun _ := ()
  invFun _ := pureId 0
  left_inv q := by
    apply Subtype.ext
    change (0,0,0) = q.val
    rcases pure_shape 0 q with h | h
    · exact h.symm
    · simpa only [mul_zero] using h.symm
  right_inv x := by cases x; rfl

private def pureNonzeroEquiv (a : F) (ha : a ≠ 0) : CoeffOrbit (a,0,0) ≃ Bool := by
  have distinct : a ≠ 4*a := by
    intro e
    have h3 : (3 : F) * a = 0 := by
      calc
        _ = 4*a-a := by ring
        _ = 0 := sub_eq_zero.mpr e.symm
    exact (mul_ne_zero (by decide) ha) h3
  refine
    { toFun := fun q => decide (q.val.1 = 4*a)
      invFun := fun b => if b then pureFour a else pureId a
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    rcases pure_shape a q with h | h
    · have hval : q.val.1 = a := congrArg Prod.fst h
      simp only [hval,distinct,decide_false]
      exact Subtype.ext h.symm
    · have hval : q.val.1 = 4*a := congrArg Prod.fst h
      simp only [hval,decide_true,ite_true]
      exact Subtype.ext h.symm
  · intro b
    cases b with
    | false => change decide (a = 4*a) = false; simp [distinct]
    | true => change decide (4*a = 4*a) = true; simp

theorem pure_zero_coeff_card : Nat.card (CoeffOrbit (0,0,0)) = 1 := by
  rw [Nat.card_congr pureZeroEquiv,Nat.card_eq_fintype_card]; decide

theorem pure_nonzero_coeff_card (a : F) (ha : a ≠ 0) :
    Nat.card (CoeffOrbit (a,0,0)) = 2 := by
  rw [Nat.card_congr (pureNonzeroEquiv a ha),Nat.card_eq_fintype_card]; decide

private def swapCoeff (q : Coeff) : Coeff := (q.1,q.2.2,q.2.1)

private theorem swap_move (u v : Fˣ) (x y : F) (p : Coeff) :
    swapCoeff (movedCoeffs u v x y p) = movedCoeffs v u y x (swapCoeff p) := by
  apply Prod.ext
  · dsimp only [swapCoeff,movedCoeffs]
    ring
  · apply Prod.ext <;> dsimp only [swapCoeff,movedCoeffs] <;> ring

private def cubicSwap : CoeffOrbit (0,1,0) ≃ CoeffOrbit (0,0,1) where
  toFun q := ⟨swapCoeff q.val, by
    obtain ⟨u,v,x,y,e⟩ := q.property
    exact ⟨v,u,y,x,(swap_move u v x y (0,1,0)).symm.trans (congrArg swapCoeff e)⟩⟩
  invFun q := ⟨swapCoeff q.val, by
    obtain ⟨u,v,x,y,e⟩ := q.property
    exact ⟨v,u,y,x,(swap_move u v x y (0,0,1)).symm.trans (congrArg swapCoeff e)⟩⟩
  left_inv q := Subtype.ext (by rcases q with ⟨⟨a,b,c⟩,h⟩; rfl)
  right_inv q := Subtype.ext (by rcases q with ⟨⟨a,b,c⟩,h⟩; rfl)

theorem column_cubic_coeff_orbit_card : Nat.card (CoeffOrbit (0,0,1)) = 20 :=
  (Nat.card_congr cubicSwap.symm).trans one_cubic_coeff_orbit_card

/-- The six counts are for ordinary stabilizer orbits in the strip quotient before adjoining
transposition. Transposition exchanges the two entries with a single cubic term. -/
theorem table_abc_page_cards :
    Nat.card (TablePageOrbit (0,0,0)) = 1 ∧
    Nat.card (TablePageOrbit (1,0,0)) = 2 ∧
    Nat.card (TablePageOrbit (2,0,0)) = 2 ∧
    Nat.card (TablePageOrbit (0,1,0)) = 20 ∧
    Nat.card (TablePageOrbit (0,0,1)) = 20 ∧
    Nat.card (TablePageOrbit (0,1,1)) = 80 :=
  ⟨(tablePage_card_eq (0,0,0)).trans pure_zero_coeff_card,
    (tablePage_card_eq (1,0,0)).trans (pure_nonzero_coeff_card 1 (by decide)),
    (tablePage_card_eq (2,0,0)).trans (pure_nonzero_coeff_card 2 (by decide)),
    (tablePage_card_eq (0,1,0)).trans one_cubic_coeff_orbit_card,
    (tablePage_card_eq (0,0,1)).trans column_cubic_coeff_orbit_card,
    tableBothPage_card⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
