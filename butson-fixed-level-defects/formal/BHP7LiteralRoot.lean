module

public import BHP7QuadraticStatement

public section

namespace Butson.EightGap.Spin.Digits.Six

export BHP7Quadratic (literalRoot)

theorem literalRoot_primitive : IsPrimitiveRoot literalRoot 8 :=
  Complex.isPrimitiveRoot_exp 8 (by decide)

end Butson.EightGap.Spin.Digits.Six
