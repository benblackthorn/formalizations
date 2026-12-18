module

public import ConductorDescent.Applications.QuarterFields
public import ConductorDescent.Census24.PositiveFrame

/-!
# The 462 signs in a slot

Put the membership bit of a slot in each of 462 consecutive
fields. Three blocks per slot suffice to display these integers.
The bitwise difference of two slots marks precisely the choices
for which their signs are opposite.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Binary Pentagon.Positive

/-- All twelve membership patterns in blocks. -/
@[expose]
noncomputable def patterns : List (ℕ × ℕ × ℕ) := eval% ((List.range 12).map fun i =>
  let v := (delta% masks).foldr (fun m x => (x <<< 48) + (m.testBit i).toNat) 0
  (v % 2^7392, (v >>> 7392) % 2^7392, v >>> 14784))

/-- Membership of one slot for the 462 choices. -/
@[expose]
noncomputable def pattern (i : ℕ) :=
  let p := patterns.getD i (0,0,0)
  p.1 + (p.2.1 <<< 7392) + (p.2.2 <<< 14784)

/-- A single unit in each field. -/
@[expose]
def ones := ((1 <<< (462*48))-1)/(2^48-1)

theorem ones_eq : ones = pack 48 (fun _ => 1) 462 := by decide +kernel

theorem pattern_eq {i : ℕ} (hi : i < 12) :
    pattern i = pack 48 (fun a => (pick a i).toNat) 462 := by
  have hh : ∀ z : Fin 12, pattern z.val = pack 48 (fun a => (pick a z.val).toNat) 462 :=
    by decide +kernel
  exact hh ⟨i,hi⟩

theorem different {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    pattern i ^^^ pattern j = pack 48 (fun a => if pick a i = pick a j then 0 else 1) 462 := by
  have hb (k a : ℕ) (_ : a < 462) : (pick a k).toNat < 2^48 := by
    cases pick a k <;> decide
  rw [pattern_eq hi, pattern_eq hj, xor_fields (by decide) (hb i) (hb j)]
  exact pack_congr fun a _ => by cases pick a i <;> cases pick a j <;> decide

end ConductorDescent.Pentagon.Quarter
