module

public import ConductorDescent.Census24.Adjoints

/-!
# Reducing three-column nodes by symmetries

Two base-six digits select the two shifts and adjoints. The
remaining choices prescribe exchange, the common time direction
and a nonzero inverse scale on the alphabet.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Optional exchange of the two rows. -/
@[expose]
def exchange (e : Bool) (p : Node) : Node := if e then p.swap else p

/-- Read one of the four nonzero alphabet residues. -/
@[expose]
def multiplier (i : ℕ) : ZMod 5 := ↑(i%4+1)

/-- Apply the indicated motion to the compressed node. -/
@[expose]
def motion (p : Node) (i : ℕ) : Node :=
  let c := multiplier (i/144)
  let m := i/72%2 == 1
  let e := i/18%2 == 1
  let f := i/3%2 == 1
  exchange (i/36%2 == 1)
    (move m c e (i/6%3) p.1,move m c f (i%3) p.2)

theorem exchange_bound (e : Bool) (p : Node) :
    (atNode 3 p).card ≤ (atNode 3 (exchange e p)).card := by
  cases e
  · exact le_rfl
  apply card_le_card_of_injOn Prod.swap
  · intro P hP
    obtain ⟨hv,ha,hb⟩ := mem_fibre.mp hP
    exact mem_fibre.mpr ⟨hv.swap,hb,ha⟩
  exact Prod.swap_injective.injOn

theorem multiplier_ne (i : ℕ) : multiplier i ≠ 0 := by
  intro h
  have e := congrArg ZMod.val h
  rw [multiplier, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i%4+1 < 5),
    ZMod.val_zero] at e
  omega

theorem motion_bound (p : Node) (i : ℕ) :
    (atNode 3 p).card ≤ (atNode 3 (motion p i)).card := by
  exact (moved_bound p (i/72%2 == 1) (multiplier_ne (i/144)) (i/18%2 == 1)
    (i/3%2 == 1) (i/6%3) (i%3)).trans (exchange_bound _ _)

end ConductorDescent.Census24
