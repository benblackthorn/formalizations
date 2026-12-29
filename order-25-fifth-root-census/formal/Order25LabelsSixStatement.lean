module

public import Order25FifthCensusStatement

/-! Define the six constant-profile representatives with the Fourier characteristic polynomial.
-/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.SixTables

/-- Ordered labels: 000, 100, 200, 010, 001, 011. -/
@[expose]
def code (n : Fin 6) : ZMod 5 × ZMod 5 × ZMod 5 :=
  if n = 0 then (0,0,0) else if n = 1 then (1,0,0) else
  if n = 2 then (2,0,0) else if n = 3 then (0,1,0) else
  if n = 4 then (0,0,1) else (0,1,1)

/-- The indexed constant-profile exponent table with phase s²k²(A + Bs + Ck). -/
@[expose]
def member (n : Fin 6) (i j : Axis) : ZMod 5 :=
  i.2 * j.1 + i.1 * j.2 +
    i.1 ^ 2 * j.1 ^ 2 * ((code n).1 + (code n).2.1 * i.1 + (code n).2.2 * j.1)

end LegendrePairs.Order25.FifthCensus.SixTables
end
