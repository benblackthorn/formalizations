module

public import RFT31P26LagCertificate
import RFT31P17Literal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate

open P26Certificate (color height Coefficient LagCoefficients colourVector addCoefficient)

/-- Reuse the three central bins and omission count; add both actual
outer bins. The old width-one omission condition is not imposed. -/
structure FiveBins where
  /-- Middle three Laurent bins and the count outside them after separating powers two. -/
  central : LagCoefficients
  /-- Coefficient at exponent minus two. -/
  negTwo : Coefficient
  /-- Coefficient at exponent two. -/
  posTwo : Coefficient

/-- Accumulate a coefficient by height difference, separating the two extreme bins. -/
abbrev insert (d : Int) (v : Coefficient) (a : FiveBins) : FiveBins :=
  if d = -2 then { a with negTwo := addCoefficient a.negTwo v }
  else if d = 2 then { a with posTwo := addCoefficient a.posTwo v }
  else { a with central := P26Certificate.insert d v a.central }

/-- Five Laurent coefficient bins obtained from the 26 terms of a lag. -/
abbrev coefficients (p : Fin 29) (b : Bool) (h : Time) : FiveBins :=
  (List.range 26).foldl (fun a (n : ℕ) =>
    let j := (n : Time)
    let d := height p b (j + h) - height p b j
    let c := (color p b (j + h) + 2 * color p b j) % 3
    insert d (colourVector c) a) ⟨⟨(0, 0), (0, 0), (0, 0), 0⟩, (0, 0), (0, 0)⟩

/-- Odd-lag coefficient list for family 18. -/
abbrev odd18 : List Int :=
  [0,-1,0,-1,0,1,0,1,0,-1,0,1,0,0,0,1,0,-1,0,1,0,1,0,-1,0,-1]

/-- Even-lag coefficient list for family 27. -/
abbrev even27 : List Int :=
  [0,0,-1,0,1,0,-1,0,-1,0,1,0,1,0,1,0,1,0,-1,0,-1,0,1,0,-1,0]

/-- Change the sign on the second strand. -/
abbrev signed (b : Bool) (a : Int) := if b then -a else a

/-- First harmonic coefficient of family 18 with strand sign. -/
abbrev a18 (b : Bool) (h : Nat) := signed b (odd18.getD h 0)
/-- First harmonic coefficient of family 27 with strand sign. -/
abbrev a27one (b : Bool) (h : Nat) := signed b (even27.getD h 0)
/-- Second harmonic coefficient of family 27 from the negated family 18 coefficient. -/
abbrev a27two (b : Bool) (h : Nat) := -a18 b h

/-- Coefficient pair for an integer multiple of the common colour factor. -/
abbrev pair (a : Int) : Coefficient := (a, 2 * a)

/-- Expected five bins from the two harmonic coefficient sequences. -/
abbrev reference (a₁ a₂ : Nat → Int) (h : Nat) : FiveBins :=
  ⟨⟨pair (-a₁ h), (if h = 0 then 26 else -1, 0), pair (a₁ h), 0⟩,
    pair (-a₂ h), pair (a₂ h)⟩

/-- Computed bins at thirteen consecutive lags. -/
abbrev actualHalf (p : Fin 29) (b : Bool) (s : Nat) :=
  (List.range 13).map fun j => coefficients p b ((s + j : Nat) : Time)

/-- Predicted bins at thirteen consecutive lags. -/
abbrev referenceHalf (a₁ a₂ : Nat → Int) (s : Nat) :=
  (List.range 13).map fun j => reference a₁ a₂ (s + j)

theorem row18_A_first : actualHalf 17 false 0 = referenceHalf (a18 false) (a18 false) 0 := rfl
theorem row18_A_last : actualHalf 17 false 13 = referenceHalf (a18 false) (a18 false) 13 := rfl
theorem row18_B_first : actualHalf 17 true 0 = referenceHalf (a18 true) (a18 true) 0 := rfl
theorem row18_B_last : actualHalf 17 true 13 = referenceHalf (a18 true) (a18 true) 13 := rfl
theorem row27_A_first : actualHalf 26 false 0 = referenceHalf (a27one false) (a27two false) 0 := rfl
theorem row27_A_last :
    actualHalf 26 false 13 = referenceHalf (a27one false) (a27two false) 13 := rfl
theorem row27_B_first : actualHalf 26 true 0 = referenceHalf (a27one true) (a27two true) 0 := rfl
theorem row27_B_last : actualHalf 26 true 13 = referenceHalf (a27one true) (a27two true) 13 := rfl

private theorem half_at {p : Fin 29} {b : Bool} {a₁ a₂ : Nat → Int} {s i : Nat}
    (H : actualHalf p b s = referenceHalf a₁ a₂ s) (hi : i < 13) :
    coefficients p b ((s + i : Nat) : Time) = reference a₁ a₂ (s + i) := by
  have E := congrArg (fun xs : List FiveBins => xs[i]?) H
  change
    ((List.range 13).map (fun j => coefficients p b ((s + j : Nat) : Time)))[i]? =
    ((List.range 13).map (fun j => reference a₁ a₂ (s + j)))[i]? at E
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.some.injEq] at E
  exact E

private theorem from_halves {p : Fin 29} {b : Bool} {a₁ a₂ : Nat → Int}
    (H0 : actualHalf p b 0 = referenceHalf a₁ a₂ 0)
    (H13 : actualHalf p b 13 = referenceHalf a₁ a₂ 13) (h : Time) :
    coefficients p b h = reference a₁ a₂ h.val := by
  have hh : h.val < 26 := ZMod.val_lt h
  by_cases H : h.val < 13
  · have E := half_at H0 H
    rw [Nat.zero_add, ZMod.natCast_zmod_val] at E
    exact E
  · have Hi : h.val - 13 < 13 := by omega
    have E := half_at H13 Hi
    have Hj : 13 + (h.val - 13) = h.val := by omega
    rw [Hj, ZMod.natCast_zmod_val] at E
    exact E

theorem coefficients18 (b : Bool) (h : Time) :
    coefficients 17 b h = reference (a18 b) (a18 b) h.val := by
  cases b
  · exact from_halves row18_A_first row18_A_last h
  · exact from_halves row18_B_first row18_B_last h

theorem coefficients27 (b : Bool) (h : Time) :
    coefficients 26 b h = reference (a27one b) (a27two b) h.val := by
  cases b
  · exact from_halves row27_A_first row27_A_last h
  · exact from_halves row27_B_first row27_B_last h

theorem outside_zero (b : Bool) (h : Time) :
    (coefficients 17 b h).central.outside = 0 ∧
    (coefficients 26 b h).central.outside = 0 := by
  rw [coefficients18, coefficients27]
  exact ⟨rfl, rfl⟩

/-- Sum over thirteen indices in one parity class. -/
abbrev paritySum (a : Nat → Int) (e : Nat) :=
  ((List.range 13).map fun j => a (2 * j + e)).sum

theorem parity_sums (b : Bool) :
    paritySum (a18 b) 0 = 0 ∧ paritySum (a18 b) 1 = 0 ∧
    paritySum (a27one b) 0 = 0 ∧ paritySum (a27one b) 1 = 0 ∧
    paritySum (a27two b) 0 = 0 ∧ paritySum (a27two b) 1 = 0 := by
  cases b <;> decide

theorem time_zero (b : Bool) :
    color 17 b 0 = 0 ∧ height 17 b 0 = 0 ∧ color 26 b 0 = 0 ∧ height 26 b 0 = 0 := by
  cases b <;> decide

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate
