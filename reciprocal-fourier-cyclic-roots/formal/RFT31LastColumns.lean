module

public import RFT31LastTarget
public import RFT31LastCheck

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

/-- Sum of the first n values by recursion. -/
@[expose] def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

/-- Sum of 26 by 26 packed digits for a fixed frequency. -/
abbrev column (d p a k : ℕ) :=
  total (fun h => total (fun j => digit 8 d (entry p a k h j)) 26) 26

/-- Target column sum with increments two and six at the two marked labels. -/
abbrev result (f g k : ℕ) :=
  4 + (if k = f then 2 else 0) + (if k = g then 6 else 0)

/-- Check all 26 column sums modulo eight against the marked targets. -/
abbrev entire (d p a f g : ℕ) :=
  every (fun k => column d p a k % 8 == result f g k % 8) 26

/-- Check the first thirteen column sums for residue four modulo eight. -/
abbrev short (d p a : ℕ) :=
  every (fun k => column d p a k % 8 == 4) 13

/-- Check reduction of every packed digit index by the proposed period. -/
abbrev periodTest (d r : ℕ) :=
  scan (fun n => digit 8 d n == digit 8 d (n%r))

/-- An admissible table with value four at zero and period dividing the conductor. -/
@[expose] def ready (d r : ℕ) : Prop :=
  admissible (read 8 d) ∧ read 8 d 0 = 4 ∧ r ∣ conductor ∧
    ∀ x y : ℕ, x ≡ y [MOD r] → read 8 d x = read 8 d y

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
