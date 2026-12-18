module

public import ConductorDescent.Census24.PositiveFrame

/-!
# Bit patterns shared by all parents

Each of twelve integers has a bit in every seventeenth place.
It records whether a given slot belongs to the selected half.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- One in each of the first `n` fields of width seventeen. -/
@[expose]
def units (n : ℕ) := ((1 <<< (17*n))-1)/131071

/-- Repeat a block of width `d` up to `2^k` times by doubling. -/
@[expose]
def tile (d x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n == 0 then 0 else x
  | k+1, n =>
    let h := tile d x k (n/2)
    let v := h + (h <<< (d*(n/2)))
    if n%2 == 0 then v else x + (v <<< d)

/-- Transpose the masks to read one slot at a time. -/
def transpose (ms : List ℕ) := (List.range 12).map fun s =>
  ms.foldr (fun m w => (w <<< 17) + (if m.testBit s then 1 else 0)) 0

/-- The twelve transposed bit patterns. -/
@[expose]
noncomputable def patterns : List ℕ := eval% ((delta% transpose) (delta% masks))

theorem patterns_eq : patterns = (List.range 12).map fun s =>
    Binary.pack 17 (fun a => if pick a s then 1 else 0) 462 := by
  exact Eq.trans (b := transpose masks) (by decide +kernel) (by decide +kernel)

end ConductorDescent.Pentagon.Positive
