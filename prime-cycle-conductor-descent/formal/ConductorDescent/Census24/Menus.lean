module

public import ConductorDescent.Census24.Scores

/-!
# From a valid pair to two equal keys

The left key is the computed residue. The right key is the
residue needed on the left to meet the pooled count.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- A finite indexed list of frames and their correlation residues. -/
structure Menu where
  /-- The number of frame indices, starting at zero. -/
  size : ℕ
  /-- The packed frame represented by an index in the menu. -/
  view : ℕ → Frame
  /-- The residue of the product of the forward and reverse transforms for this frame. -/
  key : ℕ → ℕ

/-- Every key is in range and gives the correct residue for each balanced reading. -/
@[expose]
def Faithful (r : ℕ) (m : Menu) : Prop :=
  ∀ i < m.size, m.key i < modulus r ∧ ∀ w : Word, Balanced w → Reads r w (m.view i) →
    (m.key i : ZMod (modulus r)) =
      (transform r false w : ZMod (modulus r)) * transform r true w

/-- The menu for one side of a binary refinement. -/
@[expose]
def binary (r : ℕ) (a : Frame) : Menu :=
  ⟨width (splits r a) (r/3), child r a, score r a⟩

/-- The opposite residue, without signed arithmetic. -/
@[expose]
def opposite (r x : ℕ) : ℕ :=
  Nat.mod (Nat.sub (Nat.add (Nat.mod (target r) (modulus r)) (modulus r)) x) (modulus r)

variable {r : ℕ} {m n : Menu} {P : Words}

theorem binary_faithful (hr : Step r) (a : Frame) : Faithful (2*r) (binary r a) := by
  intro i hi
  have hp := hr.pos
  exact ⟨finish_lt (by omega : 0 < 2*r) _,fun _ hw ha => score_eq hr hw hi ha⟩

theorem opposite_cast {x : ℕ} (hx : x < modulus r) :
    (opposite r x : ZMod (modulus r)) = (target r : ZMod (modulus r)) - x := by
  change (↑((target r % modulus r + modulus r - x) % modulus r) : ZMod (modulus r)) = _
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_mod]

theorem matching (hr : r ∣ 24) (hf : Faithful r m) (hg : Faithful r n)
    (hp : Valid P) {i j : ℕ} (hi : i < m.size) (hj : j < n.size)
    (ha : Reads r P.1 (m.view i)) (hb : Reads r P.2 (n.view j)) :
    m.key i = opposite r (n.key j) := by
  obtain ⟨hl,ex⟩ := hf i hi
  obtain ⟨hs,ey⟩ := hg j hj
  have ht : opposite r (n.key j) < modulus r := Nat.mod_lt _ (by omega)
  apply Nat.ModEq.eq_of_lt_of_lt _ hl ht
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [opposite_cast hs, eq_sub_iff_add_eq, ex _ hp.1 ha, ey _ hp.2.1 hb]
  exact required hr hp

end ConductorDescent.Census24
