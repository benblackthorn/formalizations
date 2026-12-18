module

public import ConductorDescent.NineMotion.Capacity.Proposal
public import ConductorDescent.Applications.PlaneBasics

/-!
# The simultaneous support comparisons

Rows 0 to 171 give four copies of 43 supports, one copy for
each chosen lag. The following four blocks of 172 give the
corresponding children and up to three further deletions.
The remaining rows are the initial chains.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

open OddCatalog Pentagon.Binary Plane

/-- Active row addresses. -/
@[expose]
def page : ℕ := 2 ^ 28981 - 1

/-- Complement within the page. -/
@[expose]
def other (x : ℕ) : ℕ := page ^^^ x

/-- Column j of the support envelopes. -/
@[expose]
def support (j : ℕ) : ℕ :=
  small (fun k => ColumnBank.column proposed k) j

/-- Column j of the original nine holes, for the initial chains. -/
@[expose]
def holes (j : ℕ) : ℕ :=
  small (fun k => ColumnBank.column proposed (34 + k)) j

/-- Addresses at which t is selected. -/
@[expose]
def chosen (t : ℕ) : ℕ :=
  other (anyBit (fun j => if t.testBit j then other (ColumnBank.column proposed (29 + j))
    else ColumnBank.column proposed (29 + j)) 5)

/-- Each support translated so its chosen lag is now zero. -/
@[expose]
def centered (j : ℕ) : ℕ :=
  small (fun k => anyBit (fun t => chosen t &&& support ((k + t) % 29)) 29) j

/-- Some lag other than the selected one disappears in this step. -/
@[expose]
def lost (stride : ℕ) : ℕ :=
  anyBit (fun j => support j &&& other (chosen j ||| (support j >>> stride))) 29

/-- The indicated next row still contains every other lag. -/
@[expose]
def jump : ℕ :=
  ((2 ^ 688 - 1) &&& other (lost 172)) |||
    ((2 ^ 28980 - 2 ^ 860) &&& other (lost 1))

/-- Addresses whose supports lie inside the indicated support. -/
@[expose]
def within (a : ℕ) : ℕ :=
  other (anyBit (fun j => if (support j).testBit a then 0 else support j) 29)

/-- An initial chain can pass its remaining support to one of the four-lag tests. -/
@[expose]
def pass : ℕ := (2 ^ 28981 - 2 ^ 860) &&& anyBit within 43

/-- A dilation of a small factor, with the translation removed. -/
@[expose]
def sites (u d : ℕ) : List ℕ :=
  (List.range 29).filter fun j => (initial ((d * j) % 29)).testBit u

/-- A possible opposite site must avoid every absent difference. -/
@[expose]
def common (j : ℕ) : List ℕ → ℕ
  | [] => page
  | a :: rest => centered ((j + 29 - a) % 29) &&& common j rest

/-- Available positions in the translated envelope. -/
@[expose]
def available (s : List ℕ) (j : ℕ) : ℕ := small (fun k => common k s) j

/-- A factor is eligible only with enough available positions. -/
@[expose]
def eligible (s : List ℕ) : ℕ :=
  enough ((List.range 29).map (available s)) (s.length == 4)

/-- Upper bounds for incidence at the chosen lag. -/
@[expose]
def charges (s : List ℕ) : List ℕ := s.map (available s)

/-- At least three incidences in a list of length at most five. -/
@[expose]
def heavy (xs : List ℕ) : ℕ :=
  let a := compress xs
  let b := compress a.2
  let c := compress b.2
  c.1 ||| (a.1 &&& b.1)

/-- Align one of the four copies with the first. -/
@[expose]
def copy (k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map fun x => (x &&& (2 ^ 172 - 1)) >>> (k * 43)

/-- Charge all four selected lags to the same small factor. -/
@[expose]
def four (xs : List ℕ) : List ℕ :=
  copy 0 xs ++ copy 1 xs ++ copy 2 xs ++ copy 3 xs

/-- A violation of either deletion rule for the indicated small factor. -/
@[expose]
def violation (s : List ℕ) : ℕ :=
  let x := charges s
  eligible s &&& (((2 ^ 28981 - 2 ^ 172) &&& other pass &&& (other jump ||| heavy x)) |||
    ((2 ^ 43 - 1) &&& enough (four x) true))

/-- Every dilation of all small-factor masks in a consecutive block. -/
@[expose]
def test (a n : ℕ) : ℕ :=
  anyBit (fun i => anyBit (fun d => violation (sites (a+i) (d+1))) 28) n

end ConductorDescent.NineMotion.Capacity
