module

public import BHT11SwapGraph

public section

/- Only the 5 by 5 first-return section is classified by finite reduction. -/
noncomputable section
namespace Butson.ShiftChart.Swap.Graph.One

/-- Involution of the quintic sites interchanging three and four. -/
def sigma (s : F) : F := if s = 3 then 4 else if s = 4 then 3 else s

theorem exceptional (s : F) : perm 4 s = sigma s := by
  simp [perm_apply, sigma]

theorem sigma_twice : ∀ s : F, sigma (sigma s) = s := by decide

/-- Reflect the second site about the first in permuted coordinates. -/
def turn (s r : F) : F := sigma (2 * sigma s - sigma r)
/-- Follow the permuted reflection by ordinary reflection about the first site. -/
def ret (s r : F) : F := s - (turn s r - s)

theorem turn_value (s r : F) :
    sigma (turn s r) - sigma s = sigma s - sigma r := by
  unfold turn
  rw [sigma_twice]
  ring

theorem ret_value (s r : F) : s - ret s r = turn s r - s := by
  unfold ret
  ring

/-- Code of the first-return orbit of a pair of quintic sites. -/
def code (s r : F) : Fin 17 :=
  if s = 0 then
    if r = 0 then 0 else if r = 1 ∨ r = 2 then 1 else 2
  else if s = 1 then
    if r = 0 then 3 else if r = 1 then 4 else if r = 2 then 5 else
      if r = 3 then 6 else 7
  else if s = 2 then
    if r = 0 ∨ r = 1 then 8 else if r = 2 then 9 else 10
  else if s = 3 then
    if r = 0 ∨ r = 2 then 11 else if r = 1 ∨ r = 4 then 12 else 13
  else
    if r = 0 ∨ r = 2 then 14 else if r = 1 ∨ r = 3 then 15 else 16

/-- One pair of sites for each of the seventeen first-return orbits. -/
def witness (l : Fin 17) : F × F :=
  match l.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 3)
  | 3 => (1, 0)
  | 4 => (1, 1)
  | 5 => (1, 2)
  | 6 => (1, 3)
  | 7 => (1, 4)
  | 8 => (2, 0)
  | 9 => (2, 2)
  | 10 => (2, 3)
  | 11 => (3, 0)
  | 12 => (3, 1)
  | 13 => (3, 3)
  | 14 => (4, 0)
  | 15 => (4, 1)
  | _ => (4, 4)

theorem code_stable : ∀ s r : F, code s (ret s r) = code s r := by decide

theorem code_witness : ∀ l : Fin 17, code (witness l).1 (witness l).2 = l := by
  decide

theorem witness_step : ∀ s r : F,
    witness (code s r) = (s,r) ∨ witness (code s r) = (s,ret s r) := by
  decide

end Butson.ShiftChart.Swap.Graph.One
end
