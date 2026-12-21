module

public import WGeoGrid

/-! # Routing sites for the three families of parallel wires -/

public section
noncomputable section

open Classical OAI.NumberTheory.Transcendence.Tensor
namespace WalshRank.Bridge.Grid

variable {r : ℕ} {A : Type}

/-- Grid center `(-2 * i / r) • p + (-2 * j / r) • q` in the plane (zero if `r = 0`). -/
@[expose]
def hub (p q : Plane) (r i j : ℕ) : Plane :=
  (-2 * i / (r : ℝ)) • p + (-2 * j / (r : ℝ)) • q

/-- Plane vector `p` scaled by `(r : ℝ)⁻¹`, equal to `0` when `r = 0`. -/
@[expose]
def shrink (r : ℕ) (p : Plane) : Plane := (r : ℝ)⁻¹ • p

/-- Plane center of cell `c` at `hub p q r c.1.val c.2.val`. -/
@[expose]
def loc (p q : Plane) (c : Cell r) : Plane := hub p q r c.1.val c.2.val

/-- The input end of the ith signal line in the p direction. -/
@[expose]
def xp (p q : Plane) (i : Fin r) : Plane := hub p q r 0 i.val + shrink r p
/-- The input end of the ith signal line in the q direction. -/
@[expose]
def yp (p q : Plane) (i : Fin r) : Plane := hub p q r i.val 0 + shrink r q
/-- The output end of the ith signal line in the p direction. -/
@[expose]
def xm (p q : Plane) [NeZero r] (i : Fin r) : Plane :=
  loc p q (last r,i) - shrink r p
/-- The output end of the ith signal line in the q direction. -/
@[expose]
def ym (p q : Plane) [NeZero r] (i : Fin r) : Plane :=
  loc p q (i,last r) - shrink r q

/-- Diagonal offset of `l`: `l.2.val + 1` when `l.1 = true`, and `l.2.val` when `l.1 = false`. -/
@[expose]
def shift (l : Line r) : ℕ := if l.1 then l.2.val+1 else l.2.val
/-- Number of grid cells `r - shift l` on diagonal `l`, equal to `0` on the empty diagonal. -/
@[expose]
def spanLen (l : Line r) : ℕ := r - shift l

/-- Start site of `l`: `hub` at `(shift l, 0)` if `l.1` else `(0, shift l)`, plus `shrink r d`. -/
@[expose]
def dp (p q d : Plane) (l : Line r) : Plane :=
  (if l.1 then hub p q r (shift l) 0 else hub p q r 0 (shift l)) + shrink r d
/-- End site of diagonal `l`, shifted from `dp p q d l` by `-(2 * spanLen l / r) • d`. -/
@[expose]
def dm (p q d : Plane) (l : Line r) : Plane :=
  dp p q d l - (2 * (spanLen l : ℝ) / (r : ℝ)) • d

/-- Layout placing `Entry A r` at `xp`, `yp` and each `Path A r` pair at its cell exit sites. -/
@[expose]
def front (p q : Plane) (A : Type) (r : ℕ) : Layout Plane (Entry A r × Path A r) :=
  (Layout.pi fun i => (Layout.atom (xp p q i) A).prod (Layout.atom (yp p q i) A)).prod
   (Layout.pi fun c => (Layout.atom (loc p q c - shrink r p) A).prod
     (Layout.atom (loc p q c - shrink r q) A))

/-- Total distance from `P, -P, Q, -Q` to four families of `r` endpoints `xp, xm, yp, ym`. -/
@[expose]
def endsCost (p q P Q : Plane) (r : ℕ) [NeZero r] : ℝ :=
  ∑ i : Fin r, ((dist P (xp p q i) + dist (-P) (xm p q i)) +
                (dist Q (yp p q i) + dist (-Q) (ym p q i)))

/-- Total distance linking `D, -D` to the endpoints `dp, dm` of all `2r` diagonals. -/
@[expose]
def ropeCost (p q d D : Plane) (r : ℕ) : ℝ :=
  ∑ l : Line r, (dist D (dp p q d l) + dist (-D) (dm p q d l))

/-- Geometric length `2 * ‖P‖ + 2 * ‖Q‖ + 16 * ‖D‖` of one `±P`, one `±Q`, and eight `±D` wires. -/
@[expose]
def bulk (P Q D : Plane) : ℝ := 2 * ‖P‖ + 2 * ‖Q‖ + 16 * ‖D‖

/-- Product of local cell tensors `f c (atCell x.1 x.2 c)` over all cells `c : Cell r`. -/
@[expose]
def assemble (f : Cell r → Gate A → ℂ) (x : Entry A r × Path A r) : ℂ :=
  ∏ c, f c (atCell x.1 x.2 c)

/-- Plane layout on `Ropes A r` placing all `2r` diagonal `Gate A` wires from `D` to `-D`. -/
@[expose]
def bundle (D : Plane) (A : Type) (r : ℕ) : Layout Plane (Ropes A r) :=
  Layout.pi fun _ : Line r => Layout.wire D (-D) (Gate A)

end WalshRank.Bridge.Grid
