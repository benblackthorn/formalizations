module

public import ConductorDescent.NineMotion.Middle.Trace0
public import ConductorDescent.NineMotion.Middle.Trace17
public import ConductorDescent.NineMotion.Middle.Trace33
public import ConductorDescent.NineMotion.Middle.Trace48
public import ConductorDescent.NineMotion.Middle.Trace63
public import ConductorDescent.NineMotion.Middle.Trace78
public import ConductorDescent.NineMotion.Middle.Trace93
public import ConductorDescent.NineMotion.Middle.Trace108
public import ConductorDescent.NineMotion.Middle.Trace123
public import ConductorDescent.NineMotion.Middle.Trace138
public import ConductorDescent.NineMotion.Middle.Trace153
public import ConductorDescent.NineMotion.Middle.Trace168

/-!
# All records for the third mask
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

/-- Records for the third mask, in the order of the twelve blocks. -/
@[expose] def bank : List ℕ :=
  third0 ++
  third17 ++
  third33 ++
  third48 ++
  third63 ++
  third78 ++
  third93 ++
  third108 ++
  third123 ++
  third138 ++
  third153 ++
  third168

theorem complete : series 0 183 = bank := by
  unfold bank
  rw [← verified0,
    ← verified17,
    ← verified33,
    ← verified48,
    ← verified63,
    ← verified78,
    ← verified93,
    ← verified108,
    ← verified123,
    ← verified138,
    ← verified153,
    ← verified168]
  rw [← split_series 0 17 16]
  rw [← split_series 0 33 15]
  rw [← split_series 0 48 15]
  rw [← split_series 0 63 15]
  rw [← split_series 0 78 15]
  rw [← split_series 0 93 15]
  rw [← split_series 0 108 15]
  rw [← split_series 0 123 15]
  rw [← split_series 0 138 15]
  rw [← split_series 0 153 15]
  rw [← split_series 0 168 15]

end ConductorDescent.NineMotion.Middle.Square
