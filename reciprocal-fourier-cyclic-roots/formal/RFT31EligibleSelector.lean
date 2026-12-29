module

public import RFT31EligibleStatement
import RFT31NinePartition
import RFT31NineReverse
import RFT31NineParameters
import RFT31NineRotations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

theorem exact_owner (r : Input) (k : Index) :
    ReaderSame (entry r) (key k) ↔ index r = k := by
  rw [rotations]
  constructor
  · intro h
    have he := same_trans h (same_symm (on_keys k))
    exact ((classified r (firstInput k)).mp he).trans (hit k)
  · intro h
    rw [← h]
    exact partition_conforms.1 r

theorem exception_id (r : Input) : (index r).val = 9 ↔ r = .ternary 9 := by
  cases r with
  | ternary i =>
    constructor
    · intro h
      have he : i = 9 := Fin.ext h
      rw [he]
    · intro h
      cases h
      rfl
  | circle p u =>
    constructor
    · intro h
      have hl := (circle_range p u).1
      change (circleIndex p u).val = 9 at h
      exfalso
      omega
    · intro h
      cases h
  | rigid =>
    constructor
    · intro h
      exact False.elim ((by decide : (48 : ℕ) ≠ 9) h)
    · intro h
      cases h

theorem bad_key (r : Input) : ReaderSame (entry r) (key 9) ↔ r = .ternary 9 := by
  rw [exact_owner, ← exception_id]
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

theorem reaches (k : Index) (hk : k.val ≠ 9) :
    ∃ r : Input, r ≠ .ternary 9 ∧ index r = k ∧ ReaderSame (entry r) (key k) := by
  refine ⟨firstInput k, ?_, hit k, (exact_owner _ _).mpr (hit k)⟩
  intro he
  have h := (exception_id _).mpr he
  rw [hit] at h
  exact hk h

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
