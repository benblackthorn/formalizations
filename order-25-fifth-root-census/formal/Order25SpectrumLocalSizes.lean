module

public import Order25SpectrumLocalTokens
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

public section

/- Exhibit the labelled surviving lines, not just a cardinality. Slot 011 adds
   the four anti-diagonal frequencies of intercept zero. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- All labels of the unmixed and mixed lines survive for the Fourier matrix. -/
def every : Lane 0 ≃ Token where
  toFun t := t.val
  invFun t := ⟨t,all_allowed t⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every one of the six phases retains all unmixed labels. -/
def keep (n : Fin 6) (t : Pure) : Lane n := ⟨.inl t,pure_allowed n t⟩

theorem keep_bij {n : Fin 6} (a : n ≠ 0) (b : n ≠ 5) :
    Function.Bijective (keep n) := by
  constructor
  · intro s t e
    have eq : (Sum.inl s : Token) = Sum.inl t := congrArg Subtype.val e
    exact Sum.inl.inj eq
  · rintro ⟨t,h⟩
    rcases t with t | ⟨d,p,r⟩
    · exact ⟨t,Subtype.ext rfl⟩
    · exact False.elim (b (((mixed_allowed n d p r).mp h).resolve_left a).1)

/-- The last phase retains the unmixed labels and four mixed lines with opposite frequencies. -/
def extra : Pure ⊕ NZ → Lane 5
  | .inl t => keep 5 t
  | .inr p =>
    let r : NZ := ⟨-p.val,neg_ne_zero.mpr p.property⟩
    ⟨.inr (0,p,r),(mixed_allowed 5 0 p r).mpr
      (Or.inr ⟨rfl,rfl,add_neg_cancel p.val⟩)⟩

theorem extra_bij : Function.Bijective extra := by
  constructor
  · intro x y e
    have eq := congrArg Subtype.val e
    rcases x with t | p <;> rcases y with t' | p'
    · exact congrArg Sum.inl (Sum.inl.inj eq)
    · cases (show (Sum.inl t : Token) = .inr (0,p',⟨-p'.val,neg_ne_zero.mpr p'.property⟩) from eq)
    · cases (show (Sum.inr (0,p,⟨-p.val,neg_ne_zero.mpr p.property⟩) : Token) = .inl t' from eq)
    · let pick : Token → Option NZ := fun t => Sum.elim (fun _ => none) (fun a => some a.2.1) t
      have same : some p = some p' := congrArg pick eq
      exact congrArg Sum.inr (Option.some.inj same)
  · rintro ⟨t,h⟩
    rcases t with t | ⟨d,p,r⟩
    · exact ⟨.inl t,Subtype.ext rfl⟩
    · obtain ⟨_,hd,hr⟩ := ((mixed_allowed 5 d p r).mp h).resolve_left (by decide)
      have sign : r = (⟨-p.val,neg_ne_zero.mpr p.property⟩ : NZ) :=
        Subtype.ext (opposite ((add_comm _ _).trans hr))
      subst d
      subst r
      exact ⟨.inr p,Subtype.ext rfl⟩

theorem every_size : Fintype.card (Lane 0) = 145 := by
  rw [Fintype.card_congr every]
  change Fintype.card (Pure ⊕ (F × NZ × NZ)) = _
  rw [Fintype.card_sum,pure_size,Fintype.card_prod,Fintype.card_prod,nz_size]
  change 65 + Fintype.card (ZMod 5) * (4*4) = 145
  rw [ZMod.card]

theorem lane_size (n : Fin 6) :
    Fintype.card (Lane n) = if n=0 then 145 else if n=5 then 69 else 65 := by
  by_cases e : n=0
  · subst n
    rw [ite_eq_left rfl]
    exact every_size
  rw [ite_eq_right e]
  by_cases f : n=5
  · subst n
    rw [ite_eq_left rfl,← Fintype.card_congr (Equiv.ofBijective extra extra_bij),
      Fintype.card_sum,pure_size,nz_size]
  · rw [ite_eq_right f,← Fintype.card_congr (Equiv.ofBijective (keep n) (keep_bij e f))]
    exact pure_size

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
end
