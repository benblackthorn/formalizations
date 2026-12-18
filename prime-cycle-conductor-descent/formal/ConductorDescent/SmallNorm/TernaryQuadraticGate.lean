module

public import ConductorDescent.SmallNorm.TernaryQuadraticGate0
public import ConductorDescent.SmallNorm.TernaryQuadraticGate1
public import ConductorDescent.SmallNorm.TernaryQuadraticGate2

/-!
# Labels for the quadratic comparison
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- Block of the quadratic character table selected by an index from 0 to 36. -/
@[expose]
def quadraticGateBucket (i : ℕ) :=
  if i < 18 then
    if i < 9 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            quadraticGate0
          else
            quadraticGate1
        else
          if i < 3 then
            quadraticGate2
          else
            quadraticGate3
      else
        if i < 6 then
          if i < 5 then
            quadraticGate4
          else
            quadraticGate5
        else
          if i < 7 then
            quadraticGate6
          else
            if i < 8 then
              quadraticGate7
            else
              quadraticGate8
    else
      if i < 13 then
        if i < 11 then
          if i < 10 then
            quadraticGate9
          else
            quadraticGate10
        else
          if i < 12 then
            quadraticGate11
          else
            quadraticGate12
      else
        if i < 15 then
          if i < 14 then
            quadraticGate13
          else
            quadraticGate14
        else
          if i < 16 then
            quadraticGate15
          else
            if i < 17 then
              quadraticGate16
            else
              quadraticGate17
  else
    if i < 27 then
      if i < 22 then
        if i < 20 then
          if i < 19 then
            quadraticGate18
          else
            quadraticGate19
        else
          if i < 21 then
            quadraticGate20
          else
            quadraticGate21
      else
        if i < 24 then
          if i < 23 then
            quadraticGate22
          else
            quadraticGate23
        else
          if i < 25 then
            quadraticGate24
          else
            if i < 26 then
              quadraticGate25
            else
              quadraticGate26
    else
      if i < 32 then
        if i < 29 then
          if i < 28 then
            quadraticGate27
          else
            quadraticGate28
        else
          if i < 30 then
            quadraticGate29
          else
            if i < 31 then
              quadraticGate30
            else
              quadraticGate31
      else
        if i < 34 then
          if i < 33 then
            quadraticGate32
          else
            quadraticGate33
        else
          if i < 35 then
            quadraticGate34
          else
            if i < 36 then
              quadraticGate35
            else
              quadraticGate36

/-- Two-bit decision after adding the squared quadratic character invariant. -/
@[expose]
def quadraticGate : Gate := ⟨fun x => quadraticGateBucket (x % 37)⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
