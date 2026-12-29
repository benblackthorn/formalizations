module

public import BHP7SinglePlusActual
public import BHP7SingleMinusActual
public import BHP7JointPlus
public import BHP7JointMinus
public import BHP7LiteralRoot

public section

/-! Read both joint counts and both single counts from the four digit calculations. -/

namespace Butson.EightGap.Spin.Digits.Six

theorem literal_readout :
    (∀ {J : Type} [Fintype J] [LinearOrder J] [Nonempty J] (K : Matrix J J ℝ),
      RealHadamard K → Readout K (Digits.input table literalRoot)) ∧
    ∀ r : ℕ, RealHadamard (dyadic r) ∧ Readout (dyadic r) (Digits.input table literalRoot) :=
  printed_readout literalRoot_primitive SinglePlus.actual SingleMinus.actual
    Butson.EightGap.Spin.JointPlus.ticket
    Butson.EightGap.Spin.JointMinus.ticket

end Butson.EightGap.Spin.Digits.Six
