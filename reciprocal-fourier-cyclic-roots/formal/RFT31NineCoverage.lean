module

public import RFT31NineReaderDefinitions
public import RFT31NineCircleMoves
import RFT31NineCircleCases

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Seed

/-- Roster move fixing both words and all time indices. -/
abbrev identityMove : Move := ⟨1, 1, false, fun _ => false, fun _ => 0⟩

theorem identity_on (x : Pair) : Valid identityMove ∧ act identityMove x = x := by
  refine ⟨⟨isUnit_one, isUnit_one⟩, ?_⟩
  funext b j
  simp [act, toggle, orient]

theorem embedded (i : Fin 32) : key (index (.ternary i)) = ternary i := by
  change key (Fin.castAdd 17 i) = _
  rw [key, dite_eq_left (show (Fin.castAdd 17 i).val < 32 from i.isLt)]
  rfl

theorem isolated : key (index .rigid) = rigid := rfl

theorem divisible (i : Fin 32) (b : Bool) (j : Time) : ¬ IsUnit (ternary i b j) := by
  intro h
  change IsUnit ((3 : Phase) * orderThree i b j) at h
  have hu : IsUnit (3 : Phase) := isUnit_of_mul_isUnit_left h
  exact (by decide : ¬ Nat.Coprime 3 9) ((ZMod.isUnit_iff_coprime 3 9).mp hu)

theorem primitive_rigid (b : Bool) : Primitive (rigid b) := by
  refine ⟨1, ?_⟩
  cases b <;> exact isUnit_one

end Seed

theorem Circle.primitive (p : Fin 29) (u : Fin 6) (b : Bool) :
    Primitive (specialization p u b) :=
  (Circle.sound p u (Circle.all_checks p u)).2 b

/-- Move assigned to an input, using the identity for ternary and rigid inputs. -/
abbrev witness : Input → Move
  | .ternary _ => Seed.identityMove
  | .circle p u => Circle.move p u
  | .rigid => Seed.identityMove

theorem readback (i : Input) :
    Valid (witness i) ∧ act (witness i) (entry i) = key (index i) := by
  cases i with
  | ternary j =>
    rw [Seed.embedded]
    exact Seed.identity_on _
  | circle p u => exact (Circle.sound p u (Circle.all_checks p u)).1
  | rigid =>
    rw [Seed.isolated]
    exact Seed.identity_on _

theorem covered (i : Input) : Same (entry i) (key (index i)) :=
  ⟨witness i, readback i⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
