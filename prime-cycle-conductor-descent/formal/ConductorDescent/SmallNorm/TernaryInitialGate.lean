module

public import ConductorDescent.SmallNorm.TernaryInitialGate0
public import ConductorDescent.SmallNorm.TernaryInitialGate1
public import ConductorDescent.SmallNorm.TernaryInitialGate2

/-!
# Labels for the first comparison
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- Block of the constant character table selected by an index from 0 to 52. -/
@[expose]
def initialGateBucket (i : ℕ) :=
  if i < 26 then
    if i < 13 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            initialGate0
          else
            if i < 2 then
              initialGate1
            else
              initialGate2
        else
          if i < 4 then
            initialGate3
          else
            if i < 5 then
              initialGate4
            else
              initialGate5
      else
        if i < 9 then
          if i < 7 then
            initialGate6
          else
            if i < 8 then
              initialGate7
            else
              initialGate8
        else
          if i < 11 then
            if i < 10 then
              initialGate9
            else
              initialGate10
          else
            if i < 12 then
              initialGate11
            else
              initialGate12
    else
      if i < 19 then
        if i < 16 then
          if i < 14 then
            initialGate13
          else
            if i < 15 then
              initialGate14
            else
              initialGate15
        else
          if i < 17 then
            initialGate16
          else
            if i < 18 then
              initialGate17
            else
              initialGate18
      else
        if i < 22 then
          if i < 20 then
            initialGate19
          else
            if i < 21 then
              initialGate20
            else
              initialGate21
        else
          if i < 24 then
            if i < 23 then
              initialGate22
            else
              initialGate23
          else
            if i < 25 then
              initialGate24
            else
              initialGate25
  else
    if i < 39 then
      if i < 32 then
        if i < 29 then
          if i < 27 then
            initialGate26
          else
            if i < 28 then
              initialGate27
            else
              initialGate28
        else
          if i < 30 then
            initialGate29
          else
            if i < 31 then
              initialGate30
            else
              initialGate31
      else
        if i < 35 then
          if i < 33 then
            initialGate32
          else
            if i < 34 then
              initialGate33
            else
              initialGate34
        else
          if i < 37 then
            if i < 36 then
              initialGate35
            else
              initialGate36
          else
            if i < 38 then
              initialGate37
            else
              initialGate38
    else
      if i < 46 then
        if i < 42 then
          if i < 40 then
            initialGate39
          else
            if i < 41 then
              initialGate40
            else
              initialGate41
        else
          if i < 44 then
            if i < 43 then
              initialGate42
            else
              initialGate43
          else
            if i < 45 then
              initialGate44
            else
              initialGate45
      else
        if i < 49 then
          if i < 47 then
            initialGate46
          else
            if i < 48 then
              initialGate47
            else
              initialGate48
        else
          if i < 51 then
            if i < 50 then
              initialGate49
            else
              initialGate50
          else
            if i < 52 then
              initialGate51
            else
              initialGate52

/-- Two-bit decision from the constant character invariant and its negative. -/
@[expose]
def initialGate : Gate := ⟨fun x => initialGateBucket (x % 53)⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
