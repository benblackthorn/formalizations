module

public import OAITensorPriceWidth
public import WGeoBase

/-! # A grid of crossings, with one word on each row and column -/

public section
noncomputable section

open Classical OAI.NumberTheory.Transcendence.Tensor
namespace WalshRank.Bridge.Grid

/-- Cell index in `Fin r × Fin r` for an `r × r` crossing grid. -/
abbrev Cell (r : ℕ) := SharingCycle.Label r
/-- Assignment of a label pair in `Pair A` to each cell of the `r × r` grid. -/
abbrev Path (A : Type) (r : ℕ) := Cell r → Pair A
/-- Boundary entry label pairs for the `r` lines in each of the two grid directions. -/
abbrev Entry (A : Type) (r : ℕ) := Fin r → Pair A
/-- Boundary entry and exit `Gate A` labels for the `r` lines in each grid direction. -/
abbrev Ends (A : Type) (r : ℕ) := Fin r → Gate A
/-- Index for the `2r` parallel grid diagonals, including one empty diagonal when `r > 0`. -/
abbrev Line (r : ℕ) := Bool × Fin r
/-- Endpoint pairs of the diagonal `Gate A` wires along the `2r` lines in `Line r`. -/
abbrev Ropes (A : Type) (r : ℕ) := Line r → Pair (Gate A)
/-- Combined boundary signal endpoints and diagonal `Gate A` wire endpoints of the grid. -/
abbrev Board (A : Type) (r : ℕ) := Ends A r × Ropes A r

variable {A : Type} {r : ℕ}

/-- Largest index `r - 1` in `Fin r` for nonzero `r`. -/
@[expose]
def last (r : ℕ) [NeZero r] : Fin r :=
  ⟨r-1, Nat.sub_lt (NeZero.pos r) (by decide)⟩

/-- Incoming boundary label pair for the two grid directions at index `i`. -/
@[expose]
def start (z : Ends A r) (i : Fin r) : Pair A := ((z i).1.1, (z i).2.1)

/-- Outgoing boundary label pair for the two grid directions at index `i`. -/
@[expose]
def finish (z : Ends A r) (i : Fin r) : Pair A := ((z i).1.2, (z i).2.2)

/-- Boundary exit label pair of `w` at index `i`, taken from `(last r, i)` and `(i, last r)`. -/
@[expose]
def leave [NeZero r] (w : Path A r) (i : Fin r) : Pair A :=
  ((w (last r,i)).1, (w (i,last r)).2)

/-- Label pair entering cell `c`, per axis from the prior cell in `w` or from `x` at `0`. -/
@[expose]
def enter (x : Entry A r) (w : Path A r) (c : Cell r) : Pair A :=
  (if h : 0 < c.1.val then (w (⟨c.1.val-1, by omega⟩, c.2)).1 else (x c.2).1,
   if h : 0 < c.2.val then (w (c.1, ⟨c.2.val-1, by omega⟩)).2 else (x c.1).2)

/-- Local `Gate A` at cell `c` pairing incoming coordinates of `enter x w c` with `w c`. -/
@[expose]
def atCell (x : Entry A r) (w : Path A r) (c : Cell r) : Gate A :=
  (((enter x w c).1, (w c).1), ((enter x w c).2, (w c).2))

/-- Sum of `∏ c, f c (atCell (start z) w c)` over paths `w` satisfying `leave w = finish z`. -/
@[expose]
def score [Fintype A] [NeZero r] (f : Cell r → Gate A → ℂ) (z : Ends A r) : ℂ :=
  ∑ w : Path A r, if leave w = finish z then ∏ c, f c (atCell (start z) w c) else 0

/-- Layout on `Board A r` with `r` `lines p (-p) q (-q) A` ends and `2r` `(d, -d)` ropes. -/
@[expose]
def frame (p q d : Plane) (A : Type) (r : ℕ) : Layout Plane (Board A r) :=
  ((lines p (-p) q (-q) A).pow r).prod
    (Layout.pi fun _ : Line r => Layout.wire d (-d) (Gate A))

/-- Diagonal rope identity tensor, `1` when every rope in `v` has equal endpoints, else `0`. -/
@[expose]
def straight (A : Type) (r : ℕ) (v : Ropes A r) : ℂ := ∏ l, wire (Gate A) ℂ (v l)
/-- Board identity tensor, `1` when all boundary lines and ropes have equal endpoints, else `0`. -/
@[expose]
def identityBoard (A : Type) (r : ℕ) (z : Board A r) : ℂ :=
  ((∏ i, wire A ℂ (z.1 i).1 * wire A ℂ (z.1 i).2) * straight A r z.2)

variable [AddCommGroup A] [Fintype A]

/-- Walsh phase `b.chi` on the sums of incoming boundary labels in the two grid directions. -/
@[expose]
def adjust (b : Walsh A) (z : Ends A r) : ℂ :=
  b.chi (∑ i, (z i).1.1) (∑ i, (z i).2.1)

/-- Phase-adjusted grid contraction on `Board A r`, tensored with the diagonal rope identity. -/
@[expose]
def run [NeZero r] (b : Walsh A) (f : Cell r → Gate A → ℂ) (z : Board A r) : ℂ :=
  adjust b z.1 * score f z.1 * straight A r z.2

/-- Local crossing tensor at cell `c`, selecting phase matrix `f (e c)` with twist `σ c`. -/
@[expose]
def branch (b : Walsh A) (f : Bool → PhaseMat A) (σ : Path A r)
    (e : Cell r → Bool) (c : Cell r) : Gate A → ℂ :=
  cross b (f (e c)) (σ c)

/-- Number of grid cells `c : Cell r` where `e c = true`. -/
@[expose]
def bad (e : Cell r → Bool) : ℕ := (Finset.univ.filter (fun c => e c = true)).card

end WalshRank.Bridge.Grid
