module

public import ConductorDescent.Census24.Addresses

/-!
# Three consecutive blocks

Each refinement starts with 3k parent columns. Address the three
blocks independently, then recover the second half of every split
by subtraction from the parent.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- Number of choices for each side of a parent pair. -/
@[expose]
def width (L : ℕ → List ℕ) (k : ℕ) : ℕ :=
  Nat.mul (extent L 0 k) (Nat.mul (extent L k k) (extent L (2*k) k))

/-- Place three blocks consecutively. -/
@[expose]
def chain (k : ℕ) (x y z : Frame) : Frame := fun j =>
  if j < k then x j else if j < 2*k then y (j-k) else z (j-2*k)

/-- First halves of all columns at the given address. -/
@[expose]
def low (L : ℕ → List ℕ) (k i : ℕ) : Frame :=
  let a := extent L 0 k
  let b := extent L k k
  chain k (pick L 0 (i%a)) (pick L k (i/a%b)) (pick L (2*k) (i/a/b))

/-- Recover both halves from the selected low halves. -/
@[expose]
def extend (r : ℕ) (a f : Frame) : Frame :=
  fun j => if j < r then f j else a (j-r) - f (j-r)

/-- Full child frame at an address. -/
@[expose]
def child (r : ℕ) (a : Frame) (i : ℕ) : Frame :=
  extend r a (low (splits r a) (r/3) i)

variable {L : ℕ → List ℕ} {f a : Frame} {k r : ℕ}

theorem blocks (h : ∀ j < 3*k, f j ∈ L j) :
    ∃ i < width L k, ∀ j < 3*k, low L k i j = f j := by
  obtain ⟨x,hx,ex⟩ := address (L := L) (f := f) (j := 0) (n := k)
    (fun u hu => h _ (by omega))
  obtain ⟨y,hy,ey⟩ := address (L := L) (f := f) (j := k) (n := k)
    (fun u hu => h _ (by omega))
  obtain ⟨z,hz,ez⟩ := address (L := L) (f := f) (j := 2*k) (n := k)
    (fun u hu => h _ (by omega))
  obtain ⟨p,hp,py,pz⟩ := join_address hy hz
  obtain ⟨i,hi,ix,ip⟩ := join_address hx hp
  refine ⟨i,hi,?_⟩
  intro j hj
  simp only [low, ix, ip, py, pz, chain]
  split
  · rw [ex _ (by assumption), Nat.zero_add]
  split
  · rw [ey _ (by omega), Nat.add_sub_of_le (by omega)]
  rw [ez _ (by omega), Nat.add_sub_of_le (by omega)]

theorem Step.triple (hr : Step r) : 3*(r/3) = r := by
  rcases hr with rfl | rfl | rfl <;> decide

theorem Oriented.address {w : Word} (ha : Oriented r w a) (hw : Balanced w) (hr : Step r) :
    ∃ i < width (splits r a) (r/3), Reads (2*r) w (child r a i) := by
  obtain ⟨i,hi,he⟩ := blocks (k := r/3) (f := column (2*r) w) (L := splits r a)
    (by rw [hr.triple]; exact fun _ hj => ha.allowed hw hr hj)
  rw [hr.triple] at he
  refine ⟨i,hi,?_⟩
  intro j hj
  rw [child, extend]
  split
  · exact he _ (by assumption)
  have lt : j-r < r := by omega
  rw [he _ lt, ha.1 _ lt, column_split lt, Nat.add_sub_cancel_left,
    Nat.sub_add_cancel (by omega)]

end ConductorDescent.Census24
